/-!
A finite game on words, and why replaying its exclusions is a proof.

A word gives a colour to each position. `Realizable` is what the reader has
to prove about their own objects: the words they show are closed under
renaming the colours and reordering a block, and for each such word and pair
of colours the object answers with ONE of the listed pairings, all of whose
switches are shown by objects too. `closed_of_check` turns a replay that
evaluates to `true` into the conclusion. No solver, no axiom beyond Lean's
own, and nothing about the data is assumed: every pairing is enumerated here.
-/
namespace Certo.Closure

abbrev Word := List Nat
abbrev Pairing := List (Nat × Nat)

/-- Which pairings of the ends the hidden part may use. -/
inductive Answers where
  | signed | any | noncrossing

structure Model where
  positions : Nat
  colours : Nat
  signs : List Bool
  blocks : List (List Nat)
  answers : Answers
  names : Bool -- may the colours be renamed?

/-- One answered response: the switch (a bit per pair), the renaming that
brings the result to normal form, and where that state is in the list. -/
structure Hint where
  switch : Nat
  rename : List Nat
  at_ : Nat

structure Exclusion where
  word : Word
  a : Nat
  b : Nat
  hints : List Hint

def valid (m : Model) (w : Word) : Bool :=
  w.length == m.positions && w.all (· < m.colours)

def isRenaming (m : Model) (r : List Nat) : Bool :=
  r.length == m.colours && r.all (· < m.colours) &&
    (List.range m.colours).all (fun c => r.contains c) &&
    (m.names || r == List.range m.colours)

def rename (r : List Nat) (w : Word) : Word := w.map fun c => r.getD c c

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

def put : List Nat → List Nat → Word → Word
  | i :: is, c :: cs, w => put is cs (w.set i c)
  | _, _, w => w

/-- The colours of each block, written in increasing order. -/
def reorder (blocks : List (List Nat)) (w : Word) : Word :=
  blocks.foldl (fun v b => put b (sort (b.map fun i => w.getD i 0)) v) w

def normal (m : Model) (r : List Nat) (w : Word) : Word :=
  reorder m.blocks (rename r w)

def ends (w : Word) (a b : Nat) : List Nat :=
  (List.range w.length).filter fun i => w.getD i 0 == a || w.getD i 0 == b

def compatible (m : Model) (w : Word) (i j : Nat) : Bool :=
  match m.answers with
  | .signed =>
      (m.signs.getD i true != m.signs.getD j true) == (w.getD i 0 == w.getD j 0)
  | _ => true

/-- `(before, x, after)` for every `x` of the list. -/
def splits : List Nat → List (List Nat × Nat × List Nat)
  | [] => []
  | x :: xs => ([], x, xs) :: (splits xs).map fun s => (x :: s.1, s.2.1, s.2.2)

/-- Every way of joining the ends in compatible pairs. -/
def pairings (ok : Nat → Nat → Bool) : Nat → List Nat → List Pairing
  | _, [] => [[]]
  | 0, _ => []
  | n + 1, i :: rest =>
      (splits rest).flatMap fun s =>
        if ok i s.2.1 then
          (pairings ok n (s.1 ++ s.2.2)).map ((i, s.2.1) :: ·)
        else []

/-- Every way of joining them without crossings, in cyclic order. -/
def planar : Nat → List Nat → List Pairing
  | _, [] => [[]]
  | 0, _ => []
  | n + 1, i :: rest =>
      (splits rest).flatMap fun s =>
        (planar n s.1).flatMap fun inner =>
          (planar n s.2.2).map fun outer => (i, s.2.1) :: (inner ++ outer)

def responses (m : Model) (w : Word) (a b : Nat) : List Pairing :=
  let e := ends w a b
  match m.answers with
  | .noncrossing => planar e.length e
  | _ => pairings (compatible m w) e.length e

def flip (a b : Nat) (w : Word) (i : Nat) : Word :=
  w.set i (if w.getD i 0 == a then b else a)

/-- Exchange `a` and `b` at both ends of the pairs whose bit is set. -/
def switch (a b : Nat) : Pairing → Nat → Word → Word
  | [], _, w => w
  | p :: ps, bits, w =>
      switch a b ps (bits / 2)
        (if bits % 2 == 1 then flip a b (flip a b w p.1) p.2 else w)

/-- What has to be proved about the objects the words come from. -/
structure Realizable (m : Model) (live : Word → Prop) : Prop where
  renamed : ∀ w r, live w → isRenaming m r = true → live (rename r w)
  reordered : ∀ w, live w → live (reorder m.blocks w)
  answered : ∀ w a b, live w → valid m w = true → a < m.colours →
    b < m.colours → a ≠ b →
    ∃ q ∈ responses m w a b, ∀ bits, 0 < bits → bits < 2 ^ q.length →
      live (switch a b q bits w)

def checkHint (m : Model) (out : List Word) (s : Exclusion)
    (q : Pairing) (h : Hint) : Bool :=
  decide (0 < h.switch) && decide (h.switch < 2 ^ q.length) &&
    isRenaming m h.rename &&
    out[h.at_]? == some (normal m h.rename (switch s.a s.b q h.switch s.word))

def checkAll (m : Model) (out : List Word) (s : Exclusion) :
    List Pairing → List Hint → Bool
  | [], [] => true
  | q :: qs, h :: hs => checkHint m out s q h && checkAll m out s qs hs
  | _, _ => false

def checkExclusion (m : Model) (out : List Word) (s : Exclusion) : Bool :=
  valid m s.word && decide (s.a < m.colours) && decide (s.b < m.colours) &&
    s.a != s.b && checkAll m out s (responses m s.word s.a s.b) s.hints

/-- Each round is checked against the states out BEFORE it. -/
def replay (m : Model) : List Word → List (List Exclusion) → Option (List Word)
  | out, [] => some out
  | out, r :: rs =>
      if r.all (checkExclusion m out) then
        replay m (out ++ r.map (·.word)) rs
      else none

/-- Every target, renamed as its hint says, is one of the states out. -/
def covered (m : Model) (out : List Word) : List Word → List (List Nat × Nat) → Bool
  | [], [] => true
  | w :: ws, h :: hs =>
      isRenaming m h.1 && out[h.2]? == some (normal m h.1 w) && covered m out ws hs
  | _, _ => false

theorem live_normal {m : Model} {live : Word → Prop} (h : Realizable m live)
    {w : Word} {r : List Nat} (hw : live w) (hr : isRenaming m r = true) :
    live (normal m r w) :=
  h.reordered _ (h.renamed _ _ hw hr)

theorem checkAll_sound {m : Model} {out : List Word} {s : Exclusion} :
    ∀ (qs : List Pairing) (hs : List Hint), checkAll m out s qs hs = true →
      ∀ q ∈ qs, ∃ h, checkHint m out s q h = true
  | [], _, _, q, hq => by cases hq
  | q' :: qs, [], hc, _, _ => by simp [checkAll] at hc
  | q' :: qs, h :: hs, hc, q, hq => by
      rw [checkAll, Bool.and_eq_true] at hc
      cases hq with
      | head => exact ⟨h, hc.1⟩
      | tail _ hq => exact checkAll_sound qs hs hc.2 q hq

theorem not_live_of_check {m : Model} {live : Word → Prop}
    (h : Realizable m live) {out : List Word} (hout : ∀ w ∈ out, ¬ live w)
    {s : Exclusion} (hs : checkExclusion m out s = true) : ¬ live s.word := by
  intro hw
  simp only [checkExclusion, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hs
  obtain ⟨⟨⟨⟨hv, ha⟩, hb⟩, hab⟩, hall⟩ := hs
  obtain ⟨q, hq, hlive⟩ := h.answered s.word s.a s.b hw hv ha hb hab
  obtain ⟨c, hc⟩ := checkAll_sound _ _ hall q hq
  simp only [checkHint, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hpos, hlt⟩, hr⟩, hat⟩ := hc
  exact hout _ (List.mem_of_getElem? hat)
    (live_normal h (hlive c.switch hpos hlt) hr)

theorem not_live_of_replay {m : Model} {live : Word → Prop}
    (h : Realizable m live) : ∀ (rs : List (List Exclusion)) (out res : List Word),
    (∀ w ∈ out, ¬ live w) → replay m out rs = some res → ∀ w ∈ res, ¬ live w
  | [], out, res, hout, hr => by
      simp only [replay, Option.some.injEq] at hr
      exact hr ▸ hout
  | r :: rs, out, res, hout, hr => by
      rw [replay] at hr
      split at hr
      · rename_i hall
        refine not_live_of_replay h rs _ res ?_ hr
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hout w hw
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
          exact not_live_of_check h hout (List.all_eq_true.mp hall s hs)
      · cases hr

theorem not_live_of_covered {m : Model} {live : Word → Prop}
    (h : Realizable m live) {out : List Word} (hout : ∀ w ∈ out, ¬ live w) :
    ∀ (ws : List Word) (hs : List (List Nat × Nat)),
      covered m out ws hs = true → ∀ w ∈ ws, ¬ live w
  | [], _, _, w, hw => by cases hw
  | w' :: ws, [], hc, _, _ => by simp [covered] at hc
  | w' :: ws, c :: cs, hc, w, hw => by
      simp only [covered, Bool.and_eq_true, beq_iff_eq] at hc
      cases hw with
      | head =>
          exact fun hl => hout _ (List.mem_of_getElem? hc.1.2) (live_normal h hl hc.1.1)
      | tail _ hw => exact not_live_of_covered h hout ws cs hc.2 w hw

/-- What a file states: the initial states, the rounds, and for each target
its renaming and where it ends up. -/
structure Trace where
  start : List Word
  rounds : List (List Exclusion)
  finish : List (List Nat × Nat)

def check (m : Model) (targets : List Word) (t : Trace) : Bool :=
  match replay m t.start t.rounds with
  | some out => covered m out targets t.finish
  | none => false

/-- A target that is live makes one of the initial states live. -/
theorem closed_of_check {m : Model} {live : Word → Prop} {targets : List Word}
    {t : Trace} (h : Realizable m live) (hc : check m targets t = true)
    {w : Word} (hw : w ∈ targets) (hl : live w) : ∃ v ∈ t.start, live v := by
  apply Classical.byContradiction
  intro none
  have h0 : ∀ v ∈ t.start, ¬ live v := fun v hv hv' => none ⟨v, hv, hv'⟩
  rw [check] at hc
  split at hc
  · rename_i out hr
    exact not_live_of_covered h (not_live_of_replay h _ _ out h0 hr) _ _ hc w hw hl
  · cases hc

/-- The colours at these positions are all different. -/
def distinct : List Nat → Word → Bool
  | [], _ => true
  | i :: is, w => is.all (fun j => w.getD i 0 != w.getD j 0) && distinct is w

/-- `inner` colours the inside of a piece so that every vertex sees different
colours; edge `i` is position `i` of the word, then the inner edges. -/
def extends_ (m : Model) (piece : List (List Nat)) (w inner : Word) : Bool :=
  inner.all (· < m.colours) &&
    piece.all fun es => distinct (List.range es.length)
      (es.map fun e => (w ++ inner).getD e 0)

/-- Every target, for `all`: the admissible words whose colours are numbered
in order of appearance (`names`), or every admissible word. -/
def words (m : Model) : Nat → Nat → List Word
  | 0, _ => [[]]
  | n + 1, used =>
      (List.range (if m.names then min (used + 1) m.colours else m.colours)).flatMap
        fun c => (words m n (max used (c + 1))).map (c :: ·)

def count (m : Model) (w : Word) (c : Nat) : Int :=
  (List.range w.length).foldl (fun n i =>
    if w.getD i 0 == c then
      match m.answers with
      | .signed => if m.signs.getD i true then n + 1 else n - 1
      | _ => 1 - n
    else n) 0

/-- Does every pair of colours have an answer? -/
def admissible (m : Model) (w : Word) : Bool :=
  (List.range m.colours).all fun c => count m w c == count m w 0

def allTargets (m : Model) : List Word :=
  (words m m.positions 0).filter (admissible m)

/-- A template: `inl c` is the colour `c`, `inr i` the free letter `i`. -/
def fill (letters : List (Nat ⊕ Nat)) (values : List Nat) : Word :=
  letters.map fun
    | .inl c => c
    | .inr i => values.getD i 0

def tuples (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range k).flatMap fun c => (tuples k n).map (c :: ·)

def template (m : Model) (free : Nat) (letters : List (Nat ⊕ Nat)) : List Word :=
  (tuples m.colours free).map (fill letters)

end Certo.Closure
