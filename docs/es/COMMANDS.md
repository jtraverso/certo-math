# Los sesenta y tres comandos

Agrupados por la pregunta que responden, en el mismo orden y con las mismas
palabras que `certo commands` imprime en tu terminal. Si alguna vez discrepan,
manda la terminal: se genera desde la tabla de rutas.

Cada entrada tiene los mismos cinco campos, siempre en este orden:

| Campo | Significa |
|---|---|
| **Pregunta** | qué estás preguntando realmente. Lee esto, no el nombre |
| **Spec** | el tipo que tu función `spec()` debe devolver — ver [SPECS.md](SPECS.md) |
| **Responde** | qué vuelve por el camino concluyente |
| **Certificado** | el tipo que se escribe a disco, y si re-comprobarlo necesita solver |
| **No establece** | qué **no** debe concluir un lector. La herramienta lo repite en `verify`; no son descargos de responsabilidad, son el borde de lo afirmado |

Saltar: [¿Es cierto?](#es-cierto) · [¿Mi planteamiento es sano?](#mi-planteamiento-es-sano) ·
[¿Cuán grande, cuán pequeño, cuántos?](#cuán-grande-cuán-pequeño-cuántos) ·
[¿Para todos los casos?](#vale-para-todos-los-casos) ·
[Álgebra y números](#álgebra-números-y-estructuras) ·
[Construir y ensamblar](#construir-ensamblar-conservar) ·
[Puntos de entrada](#puntos-de-entrada-y-contabilidad)

---

## ¿Es cierto?

### `certo prove`

**Pregunta** — ¿Es cierta esta afirmación bajo estas hipótesis?
**Spec** — `Spec`
**Responde** — una demostración, o un **contraejemplo con valores concretos**
**Certificado** — `unsat_core`, sin solver siempre que el núcleo sea aritmética
lineal; o `model`, siempre sin solver
**No establece** — que las hipótesis sean satisfacibles. Una demostración desde
hipótesis contradictorias es válida y no dice nada, así que la vacuidad se
comprueba en cada éxito y se reporta por nombre.

Una refutación es la mitad útil más a menudo de lo que se espera, porque viene
con valores. Se afirmaba que la restricción de densidad de un usuario forzaba
`G` casi completo; `prove` la refutó en 15 ms con `dens = 27/32` factible —ni
cerca de "casi completo", y ese número dice hacia dónde arreglar el enunciado.

```
$ certo prove examples/refute_density.py
REFUTADO  [sat]
  el contraejemplo:
    dens = 7/8
    kappa = 4
  certificado: model (no necesita solver, id 1a76b821f2cafa42)
```

**`--drat`: un núcleo booleano sin solver.** Cuando el núcleo es booleano --
incidencias, `And`/`Or`/`Implies`, `If`, `AtMost`/`AtLeast`, y conteos
`Sum(If(b, 1, 0)) <= k` en cualquier parte de una fórmula -- `prove --drat` lo
codifica con la codificación determinista de certo (un contador secuencial
por conteo), lo refuta con el CDCL interno y devuelve un
`propositional_refutation`: el núcleo, cada nombre con su fórmula, y una prueba
DRUP. `verify` vuelve a codificar el núcleo y comprueba la prueba por
propagación unitaria -- sin solver en la base de confianza
(`examples/hall_drat.py`). Un núcleo que no es booleano conserva su
certificado `unsat_core` y la corrida dice por qué (`drat_refused`).

**La mejor constante.** Cuando un enunciado refutado acota una variable por una
constante y las hipótesis son lineales, `prove` ejecuta `range` por sí mismo y
dice la constante que las hipótesis SÍ dan -- `l <= 7/2` donde se afirmó
`l <= 3` -- con su certificado `variable_range` en `best_constant`.

**Por qué no se resolvió.** Un `timeout` o `unknown` ahora lee la pregunta: su
teoría (lineal o no, entera, real, ambas), pisos y restos, divisiones por
variables, el grado, y QUÉ hipótesis trae cada cosa -- y dice lo primero que
probar en vez de "sube los límites": la aritmética entera no lineal con pisos
no tiene procedimiento de decisión, así que separa las consecuencias lineales
de los pisos del paso polinómico. En `meta["hardness"]`.

### `certo core`

**Pregunta** — ¿Qué hipótesis necesita realmente?
**Spec** — `Spec`, o `MultiSpec` para varios objetivos a la vez
**Responde** — el subconjunto insatisfacible minimal, y qué hipótesis sobraban
**Certificado** — `mus` / `unsat_core`, sin solver cuando el núcleo es lineal
**No establece** — que el conjunto de hipótesis sea minimal *conjuntamente*. Un
par puede sobrar junto sin que sobre ninguna por separado.

```
$ certo core examples/amgm.py
DEMOSTRADO -- simbólico y universal bajo las hipótesis  [unsat]
  hipótesis necesarias: a_pos, b_pos, c_pos | redundantes: noise
```

Sobre un `MultiSpec` la respuesta es una tabla, y la tabla es el punto: una
hipótesis irrelevante para un objetivo y necesaria para otro es invisible
cuando los objetivos se miran de uno en uno.

```
$ certo core examples/core_matrix.py
  hipótesis   identity  positivi  ordering
  r_ge_3            no        sí        no
  d_ge_1            no        no        no
  d_le_r            no        no        sí
  nunca usada por ningún objetivo: d_ge_1
```

`verify` también comprueba que **la tabla dice exactamente lo que dicen los
núcleos**.

### `certo farkas`

**Pregunta** — ¿Es cierta esta desigualdad, con los multiplicadores a la vista?
O: ¿son contradictorias estas hipótesis -- este programa lineal?
**Spec** — `Spec`, o un `LPSpec` / `PackingSpec`
**Responde** — los multiplicadores racionales no negativos que combinan las
hipótesis con el objetivo negado hasta que todo se cancela, más la llamada a
`linarith` / `nlinarith` lista para pegar
**Certificado** — `farkas`, **sin solver**: comprobarlo es sumar fracciones
**No establece** — nada, cuando no encuentra nada. `farkas` es incompleto a
propósito en ambos modos, así que "sin certificado" significa *esta búsqueda no
lo cerró*, nunca *falso* -- salvo que además encuentre un punto, abajo.

```
$ certo farkas examples/farkas_linear.py
DEMOSTRADO  [unsat]
  multiplicadores:
    x_ge_1                 1
    y_ge_1                 1
    __goal__               1
  Lean: linarith [x_ge_1, y_ge_1]
```

Una hipótesis con multiplicador 0 no aparece en la lista, así que el
certificado dice qué hipótesis usa realmente la demostración —`core` gratis, y
exactamente lo que mantiene pequeña una interfaz a Lean.

`--nonlinear` es `nlinarith`, fielmente: multiplica pares de hipótesis, añade
algunos cuadrados, trata cada monomio como variable fresca y corre la búsqueda
lineal sobre eso. Las filas derivadas quedan marcadas en el certificado, porque
un lector debe saber cuáles no eran hipótesis.

> **`prove` para saber. `farkas` para certificar.** El `nlsat` de Z3 es
> completo para aritmética real; esto no lo es, y a cambio te da la razón.

**Infactibilidad, preguntada directamente.** Un claim `False` (o ninguno), o un
`LPSpec` -- leído como sus cotas y restricciones, cada una una hipótesis con su
propio nombre -- pregunta si las hipótesis se contradicen entre sí. DEMOSTRADO
lleva los multiplicadores, no se llama vacuo (esa es la pregunta), y va a Lean
como `example ... : False := by linarith only [...]`. Cuando no existe una
combinación y un punto cumple las hipótesis (y el claim negado), la respuesta
es REFUTADO con ese punto, un certificado `model`, donde antes era
`unknown_solver`. Un programa entero se lee sobre los reales: una contradicción
ahí lo es también para sus puntos enteros, y el punto ofrecido es entero.

**Filas estrictas sobre los enteros** *(0.35.1)*. `b > 2 |- b >= 3` con
`b` `Int` no tiene certificado en la relajación real (2 < b < 3 es real).
Cuando esa búsqueda falla, una fila estricta lineal sobre variables `Int` se
escala a coeficientes enteros y se lee `t + 1 <= 0`; el certificado registra
cada fila original y su escala (`integer_tightened`), y `verify` re-deriva el
paso desde los sorts de la afirmación. Si ni así existe certificado, el
mensaje dice que es la RELAJACIÓN REAL la que no lo tiene, y `prove` decide
sobre los enteros.

**Conjunciones e igualdades** *(0.40)*. Una premisa `And(a >= 0, b >= 0)`
se separa en una fila por conjunto, con nombre `nombre[1]`, `nombre[2]`, ...;
antes se rechazaba como "not a comparison". Una meta que es una IGUALDAD son
dos semiespacios, que una combinación de Farkas no puede refutar: se dice
antes de correr el motor, con las dos desigualdades que demostrar en su lugar,
o `prove`.

### `certo induct`

**Pregunta** — ¿Vale para todo `n ≥ n₀`?
**Spec** — `InductSpec`
**Responde** — los casos base, el paso, **y la comprobación de que la cadena
une**
**Certificado** — `induction`; vuelve a resolver, así que no es sin solver
**No establece** — nada por parte de un solver: no hay esquema de inducción en
un solver SMT. El principio se aplica *aquí*, y `verify` lo dice siempre.

La unión es la razón de que esto sea un comando. Una base que cubre 3..8 con un
paso válido solo desde `k ≥ 10` no demuestra **nada** sobre `n = 9`, y la frase
"y de ahí por inducción" se lee exactamente igual en ambos casos.

```
$ certo induct examples/induct_sum.py
DEMOSTRADO  [unsat]
  6 casos base k=3..8, paso desde k=3, encadenados por inducción
```

Pon `step_from=10` y se niega al construir —no se escribe certificado—. Falsifica
uno después y la verificación vuelve a atraparlo:

```
[XX] el paso empieza no más tarde de donde acaba la base  (paso desde k=10, la base llega a 8)
```

El paso se demuestra con el índice **libre**, que es lo que lo hace
universalmente válido: una demostración con una variable libre es una
demostración para todo valor de ella.

Lo que el paso debe demostrar no es lo que su spec suponga. certo lee `P(k)`
del objetivo del paso `P(k+1)` y exige exactamente
`(k ≥ step_from ∧ P(k)) → P(k+1)`: un paso demostrado bajo `k ≥ 10` no empieza
en 0 porque `step_from` lo diga. Si el objetivo menciona más de un entero,
nombra el índice con `InductSpec(k=...)`; si no, certo dice que no sabe cuál
es, y no escribe nada.

**Una sucesión dada por una recurrencia** *(0.39)*. `InductSpec(facts=lambda
k: [...], initial=[...])`: `facts(k)` vale en todo k (`a(k+1) == a(k) + 1`),
`initial` en índices fijos (`a(0) == 0`). Son HIPÓTESIS del teorema: el paso
se enlaza con `facts(k)` y `facts(k+1)` como premisas, un caso base en kb con
`initial` y `facts(j)` para j = k0..kb, el certificado guarda ambos
(`facts_smt2`, `initial_smt2`), y cada verificación comprueba que son
consistentes y dice que el enunciado está condicionado a ellos.

**No inductivo tal como está: el fortalecimiento, por CEGIS** *(0.39)*.
`StrengthenSpec(k, k0, prop, template, coefficients, bounds, facts, initial)`
con el mismo comando. Un `P(k)` verdadero que no se transmite -- la hipótesis
del paso admite estados que ninguna ejecución alcanza -- se fortalece con
`Q_c(k) = template(c, k)`: CEGIS sobre los coeficientes enteros `c`, cada
candidato fallido deja un punto (el índice y los valores de la sucesión ahí,
aterrizados del modelo) que el siguiente debe cumplir. Hallado: `P(k) y Q(k)`
pasa por `induct`, y el certificado registra el fortalecimiento
(`strengthened`), con `verify` comprobando que lo demostrado implica `P(k)`.
Ninguno en la plantilla: NO CONCLUYENTE, `why: template_too_small` -- la
plantilla, no P. `examples/induct_strengthen.py` halla `a(k) >= 0` para
`b(k) >= 0` en tres rondas.

---

## ¿Mi planteamiento es sano?

### `certo check`

**Pregunta** — ¿Mi régimen es no vacío — tienen estas hipótesis algún modelo?
**Spec** — `Spec`
**Responde** — con `--hypotheses-only`, un **modelo** si el régimen está
habitado, el **choque minimal** si no
**Certificado** — `model`, **sin solver**: la no vacuidad se re-comprueba solo
evaluando
**No establece** — nada sobre las hipótesis, si preguntas sin
`--hypotheses-only` y tu afirmación es el literal `False`.

Esa última línea es la trampa, y está señalizada. `check` decide
`hipótesis AND afirmación`, así que una afirmación `False` reporta
INSATISFACIBLE sean cuales sean las hipótesis. Un usuario preguntó exactamente
eso sobre un sistema que sí tiene modelos y se le dijo "no existe modelo".

```
$ certo check regime.py
INSATISFACIBLE  [unsat]
  no existe modelo -- pero la afirmación es el literal False, así que esto no
  dice nada sobre las hipótesis. Pregunta con `--hypotheses-only`.
```

```
$ certo check regime.py --hypotheses-only
SATISFACIBLE  [sat]
  el régimen es NO VACÍO: las 3 hipótesis se cumplen juntas, y aquí hay un
  punto donde lo hacen
```

**El régimen que importa.** Un teorema demostrado sobre los reales puede ser
vacuo justo donde se pensó -- `l >= 6`, `l` entero -- y un modelo de las
hipótesis en otra parte no dice nada de eso. Declara el régimen en el spec,
`s.regime("l_ge_6", l >= 6, integers=["l"])` (`integers=True` lee toda variable
real como entera); no es una hipótesis del teorema. `prove` informa entonces,
para cada régimen declarado, si las hipótesis están habitadas ahí, con un
testigo, o VACÍAS -- el teorema vacuo donde se pensó. `check --hypotheses-only
--regime l_ge_6` une un régimen a las hipótesis (un choque lo nombra), y
`--integers` lee las hipótesis solas sobre los enteros.

### `certo lint`

**Pregunta** — ¿Está bien planteado este spec, antes de gastar el cómputo?
**Spec** — cualquiera
**Responde** — hipótesis contradictorias, una familia vacía, un dominio de 10⁹,
un predicado que devuelve `bool`, un paso inductivo que empieza después de que
acabe la base
**Certificado** — ninguno, y ninguno afirmado
**No establece** — que el spec sea *correcto*. Comprueba la forma de la
pregunta, no la matemática.

Lo más barato de la herramienta. Córrelo en cada spec antes de correr el spec.

```
$ certo lint examples/lint_vacuous_regime.py
Spec -- para `certo prove / check / core`
  [XX] las hipótesis se contradicen, así que cualquier demostración será VACUA
       --válida y sobre nada. El choque es: kappa_large, density_high, sparse
  1 errores, 0 avisos, 0 notas
```

Cuatro hallazgos que se pagan solos:

| Hallazgo | Por qué importa |
|---|---|
| la afirmación es un polinomio univariado de grado ≥ 11 | `prove` cierra grado 10 en 12 ms y no cierra grado 11 en 20 s, medido sobre un enunciado trivialmente cierto. Un usuario pasó 71 minutos con un polinomio de schedule de grado 63 y obtuvo `INCONCLUSIVE [timeout]`; sustituir `t = s³` a mano dejó que certo lo cerrara en 4,3 ms |
| el paso inductivo empieza después de que acaben los casos base | `induct` también se niega —después de descargar cada caso base, que es donde se van las horas. Aquí es comparar dos enteros |
| el predicado devuelve `bool` | entonces el barrido será `reproducible`, no `certificado`. Gente que escribió el predicado ella misma ha leído mal esa diferencia |
| `integer=True` hace enteras **todas** las variables | un usuario lo leyó como "aquí dentro hay enteros" y obtuvo un diseño que no vale nada, con cada peso redondeado a cero |

Cuenta un dominio sin construirlo —`items=lambda: iter(range(10**7))` se
inspecciona, nunca se materializa— y lee el tamaño de una familia de grafos de
una tabla, así que pasar `lint` a un barrido de 11 vértices cuesta lo que
cuesta leer el archivo.

Cargar un spec lo **ejecuta**; así funcionan los specs aquí. Más allá de eso,
lint llama al predicado una vez como mucho y nunca corre el solver sobre el
objetivo.

Códigos de salida: `0` limpio o solo notas, `1` errores, `2` avisos.

### `certo audit`

**Pregunta** — ¿Cada hipótesis se gana su lugar, o mi teorema está
sobreenunciado?
**Spec** — cualquier spec con hipótesis nombradas
**Responde** — uno de cuatro veredictos por hipótesis —`needed`, `redundant`,
`domain`, `unknown`— y, para `needed`, **la asignación que rompe la afirmación
sin ella**
**Certificado** — `hypothesis_audit`; re-comprobarlo sustituye cada testigo y
vuelve a decidir el resultado, así que necesita solver — pero no la búsqueda que
lo encontró
**No establece** — que el conjunto de hipótesis sea minimal. Se quitan de una
en una.

`core` atrapa un teorema enunciado con holgura. Esto atrapa el error contrario
y más caro: un teorema enunciado **con demasiada fuerza**, formalizado, y solo
entonces descubierto como un enunciado sobre una clase más pequeña que la que
el paper afirma.

```
$ certo audit examples/hypothesis_audit.py
SATISFACIBLE  [sat]
  2 hipótesis son REDUNDANTES (n_large, connected): la afirmación sigue
  siguiéndose sin ellas, así que el teorema es más débil de lo que parece
  [REDUNDANTE] n_large
  [necesaria]  m_bounded   sin ella: connected=True, m=6, n=5
```

`connected` se plantó como señuelo obvio. `n_large` no —`n ≥ 5` se lee como si
tuviera que importar, y no importa, porque `m ≤ n − 2` ya da `m ≤ n`. La
hipótesis que no hace nada rara vez es la que alguien sospechaba.

**El testigo es el contenido, no el veredicto.** Saber que `m_bounded` hace
falta vale poco; saber que `n = 5, m = 6` la rompe es lo que te dice si
escribiste la hipótesis que querías.

**`domain` existe porque la división es total en SMT.** `n/0` no es un error en
Z3; es algún valor fijo que el solver se inventa. Quitar una hipótesis que
protege un denominador daba un "contraejemplo" instantáneo en `d = 0`, y la
hipótesis quedaba como `needed` por una razón sobre el solver y no sobre el
teorema. Ahora todo divisor que pueda anularse se recoge de antemano y cada
búsqueda queda protegida por él:

```
$ certo audit guarded.py
  1 hipótesis son obligaciones de DOMINIO (d_nonzero): quitar una no hace falsa
  la afirmación, la hace sin sentido
  [DOMINIO]    d_nonzero   sostiene: d != 0
```

Ni `needed`, porque la afirmación no se vuelve falsa sin ella; ni desde luego
`redundant`, porque quitarla da un enunciado sobre un valor que nadie definió.
Una hipótesis `domain` **no** debe quitarse —descárgala como condición lateral
en el asistente de demostración. Y la distinción se pregunta en vez de leerse
de la forma de la fórmula: pon `d >= 1` junto a `d != 0` y ese mismo `d != 0`
pasa a ser genuinamente `redundant`.

### `certo status`

**Pregunta** — ¿Dónde está todo mi proyecto?
**Spec** — ninguno; lee un directorio de certificados
**Responde** — cuatro secciones: RESULTADOS, AÚN DEBIDO, HUECO, OBSOLETO
**Certificado** — **ninguno, deliberadamente.** Un informe que se certificara a
sí mismo sería el único artefacto aquí que nadie ha comprobado
**No establece** — que los certificados verifiquen. `status` lee las
afirmaciones que otros comandos hicieron; `certo status --verify` las
re-comprueba todas.

```
$ certo status out/
19 certificados bajo out
  sweep 6   unsat_core 4   proof 3   farkas 2   gap 1   induction 1   sos 1

  RESULTADOS -- 9 certificados sobre los que nada más aquí se apoya
  AÚN DEBIDO -- 3 supuestos sobre los que descansan estos resultados
  HUECO -- 1 afirmaciones válidas que dicen menos de lo que parecen
  OBSOLETO -- 2 certificados cuyo spec se movió
```

**RESULTADOS** son los certificados sobre los que nada más en el directorio se
apoya. El certificado de un lema no es un resultado; la demostración que se
sostiene sobre él sí.

**AÚN DEBIDO** es cada puente y cada optimalidad no afirmada, incluidos los que
están tres niveles abajo. Los puentes son legítimos y a menudo inevitables;
perderles la cuenta no lo es, y es fácil perderla precisamente porque todo lo
que los rodea verifica.

**HUECO** es lo válido que dice menos de lo que parece: una demostración vacua
con su choque nombrado, un barrido cuyo predicado nadie certificó, un óptimo
que es un valor alcanzado y no un máximo demostrado. También escanea archivos
`.lean` en busca de enunciados de la forma `theorem foo : True := by`, saltando
`.lake` y `lake-packages`.

**OBSOLETO** es un certificado cuyo spec cambió desde que se emitió. No está
mal —verifica por su cuenta— pero ya no describe el archivo que tiene al lado,
y seis meses después nadie recuerda cuál.

`certo status <dir> --root CERT` responde la pregunta que un directorio no
puede: *¿el trabajo de esta semana redujo el objetivo, o cerró otro caso?*
Informa BAJO un certificado -- el árbol del que está hecho, cada nodo con su
grado de comprobación -- y lista cada obligación todavía abierta debajo:
puentes, resultados citados, supuestos, optimalidad no afirmada, casos
resueltos solo en una ventana finita, hipótesis descargadas en Lean (desde
certificados `bind` del directorio). Luego, lo que en el directorio no cuelga
de nada bajo el objetivo: trabajo, quizá, pero no en esta ruta. `--since
FILE` compara con un informe `--root --json` anterior y dice qué se descargó,
agregó o cambió bajo el objetivo.

`certo status <dir> --manifest` responde otra pregunta: *¿certifiqué todos,
exactamente una vez?* Un conteo no es esa garantía —dos corridas sobre 71
celdas con un duplicado también cuentan 72—.

El manifiesto da el conjunto en orden canónico —**por digest, no por nombre de
fichero**, así que dos personas que lo produjeron en distinto orden obtienen el
mismo número— con una huella agregada sobre la misma receta Horner que
`matrix`, y los dos tipos de duplicado reportados en vez de colapsados: el
mismo artefacto en dos rutas, y dos certificados distintos sobre el mismo
sujeto.

La omisión necesita un conjunto declarado para ser detectable siquiera, y ese
es el límite honesto. `--expect FICHERO` toma los titulares que se pretendía
producir y nombra lo que falta; sin él, el manifiesto solo dice lo que hay, y
no dice nada que no pueda saber.

También reporta las relaciones que puede **derivar**, y las deriva en vez de
leerlas: un cono declara un retículo, un certificado Smith trata de una matriz,
y la arista es una coincidencia de huellas. Ninguno menciona al otro, así que
no hay nada que falsificar. Una arista dice *estos dos tratan de la misma
matriz*, no que uno dependa del otro. La regularidad de un cono la establece su
propio `multiplicity == 1`; un Smith sobre ese retículo la corrobora y no la
carga.

**El agregado.** Bajo los recuentos por tipo, `status` dice cuánto está
comprobado -- los grados, con `--verify` --, para qué son los resultados -- los
roles declarados -- y cuántos descansan sobre algo declarado PENDIENTE, en cuyo
caso un PASS aquí es condicional. Las dependencias pendientes y las hipótesis
citadas se listan con lo que se sigue DEBIENDO.

### `certo report`

**Pregunta** — Algo salió mal: ¿es un bug de certo, de mi spec o de mi máquina
— y cómo lo reporto?
**Spec** — ninguno; se le da el comando de certo que falló
**Responde** — un triaje con su evidencia, una carpeta local y un enlace a un
issue ya rellenado
**Certificado** — ninguno; no afirma nada por sí mismo
**No establece** — que un triaje `nothing-found` signifique que el resultado es
correcto. Significa que nada de lo que certo puede comprobar lo contradijo. Si
el resultado es matemáticamente falso, dilo con `--wrong`.

    certo report opt spec.py --target 5
    certo report --wrong --certificate out/claim.json
    certo report --coverage cases spec.py
    certo report --stderr run.err parametric spec.py

**Lo importante es el triaje.** Casi todos los reportes que recibió este
proyecto no sabían decir de quién era el fallo: un error de adaptador que era de
certo, una restricción perdida que ningún solver podía notar, una descarga que
falló por la red. `report` vuelve a ejecutar el comando conservando la traza
que el CLI descarta, y concluye, con la evidencia de cada cosa:

| Triaje | Significa |
|---|---|
| `soundness` | un certificado **verifica** y se reporta falso — el peor bug que puede tener certo, reportado **en privado** |
| `certo-bug` | certo produjo un certificado que **su propio verificador rechaza** — el único veredicto seguro |
| `certo-bug?` | una excepción salió de una llamada que hizo **certo** |
| `environment` | `doctor` encuentra algo imprescindible ausente, o un módulo no se importa |
| `spec` | la excepción salió del código **del propio spec**, o `lint` reporta un error |
| `undetermined` | ninguno de los anteriores — se dice así, no se adivina |

«De quién fue la llamada» lo decide el marco más interno que pertenece a certo o
al spec, **saltando los marcos de librerías**: si certo le pasa a numpy algo mal
formado y numpy falla, es de certo; si el spec llama a una librería que falla,
es del spec.

**Una corrida que ya murió.** Una caída nativa se lleva el proceso, y un
cuelgue detenido por `--deadline` no se puede repetir dentro del proceso, así
que para esos dos la evidencia es el stderr que dejaron. `--stderr FICHERO` lee
el volcado de pila (`faulthandler` imprime uno en ambos casos) y dice qué tipo
de detención fue: una caída nativa, un corte por `--deadline` o el vigilante
en C que lo respalda. Después etiqueta cada marco como de certo, del spec, de
una librería o del **arranque** del intérprete. Una muerte en el arranque, en
un hook `.pth` antes de que corriera código de certo, se clasifica como
`environment`, y el fichero va a la carpeta.

**No se envía nada.** La carpeta incluye tu spec, que puede ser matemática sin
publicar, así que lo que se comparte lo decides tú después de leerla. Las rutas
del directorio personal pasan a `<user>` en todo salvo en la copia del spec. El
enlace abre un issue rellenado solo con la versión, la plataforma y el triaje;
para `soundness` abre en cambio el formulario privado. `--coverage` incluye
además qué tipos de pregunta no pudo resolver certo en esta máquina — solo
cuentas y tamaños, nunca qué se preguntó.

**Cuando certo está seguro, no espera a que se lo pidan.** Si un certificado
falla su propia autocomprobación, se escribe un reporte en el directorio de
datos en el acto y se imprime su ruta. En local, y sin enviarse nunca.

**Dónde (0.34).** Sin `--out` la carpeta va al directorio de datos del
usuario (`%LOCALAPPDATA%\certo\reports`, `~/.local/share/certo/reports`), no
al directorio de trabajo -- que a menudo es un workspace de otros.

**El mapa de cobertura** *(0.39)*. `certo report --coverage` imprime el mapa:
una línea por comando y RAZÓN (el código `why` de abajo), con cuántos y los
tamaños vistos (`vars 30..1635002`), de mayor a menor; `--json` da lo mismo,
más `by_reason`, `by_why` (las claves de mensaje de certo) y `by_version`.
Solo comandos, razones, conteos y tamaños -- sin nombres, valores, rutas ni
specs -- que es lo que lo hace seguro de pegar en un issue.

### `certo doctor`

**Pregunta** — ¿Puede esta instalación hacer lo que necesito?
**Spec** — ninguno
**Responde** — cada capacidad, presente o ausente, y **qué cuesta cada hueco**
**Certificado** — ninguno
**No establece** — nada; no hace ninguna afirmación matemática.

`certo doctor --launcher DIR` escribe `certo-nosite` en DIR: certo arrancado
con `python -S`, los directorios de site devueltos por el propio lanzador,
cada `.pth` leído por las rutas que agrega y NO por el código que corre -- el
gancho de arranque sobre el que `doctor` avisa queda fuera de certo y sigue
sirviendo a todos los demás programas. Un archivo, escrito solo si se pide;
borrarlo lo deshace.

```
$ certo doctor
  capacidad    presente  para qué
  z3           [ok]      prove, check, core, synth, compose
  nauty        [--]      enumeración rápida de grafos para enum y sweep

  piezas opcionales ausentes, cada una con su alternativa:
    nauty        el motor Python incorporado, cómodo hasta n=8
```

Cada fila dice tres cosas, y la tercera es la que importa. Una herramienta
opcional ausente casi nunca es fatal aquí, y una lista de cruces rojas que no
lo diga se lee como una instalación rota.

También reporta **hooks de arranque** del intérprete (un `.pth` que corre en
cada arranque cuesta tiempo real en cada invocación), una **instalación
parcial** que quedó cuando un archivo no pudo reemplazarse, y un desajuste
entre `certo --version` y la versión que `pip` tiene registrada.

`certo doctor --register-mcp` registra el servidor MCP en `.mcp.json`,
fusionando en vez de reemplazar, y comprueba que arranca. Escribe el del
directorio actual salvo que `--mcp-path ARCHIVO` indique otro. Con `--venv DIR`
el servidor arranca con el intérprete de ese entorno virtual. Antes de escribir
nada, certo comprueba que el venv pueda importar `certo` y `mcp`, y que no
ejecute ningún hook de arranque que se sepa que mata intérpretes
(`pip_system_certs` entre ellos), propio o heredado con
`--system-site-packages`. No crea nada: el venv lo haces tú. La ruta que
escribe es absoluta, así que ese `.mcp.json` pasa a ser de esta máquina.

La fila `cbc` importa con PuLP 4, que ya no trae CBC incluido. Sin
`pulp[cbc]`, las resoluciones enteras pasan a HiGHS si está instalado y se
rechazan si no, y `pulp` por sí solo nunca lo decía.

**Qué certo** *(0.39)*. El build escribe `certo/_build.json` -- el commit, si
el árbol estaba limpio, la fecha de build -- así `certo --version` y `doctor`
dicen `commit 32f0068, árbol limpio, construido el 2026-11-02` para un wheel
instalado, donde antes decían "no es un checkout". Un checkout se lee de git
al correr; `certo.build_info()` devuelve el registro.

---

## ¿Cuán grande, cuán pequeño, cuántos?

`certo doctor --repair` lista lo que dejó atrás una instalación interrumpida, y
`--repair --apply` lo borra. **La vista previa es lo que hace por defecto** y
aplicar es una segunda decisión, porque lo que se borra está dentro de
site-packages: equivocarse ahí rompe un entorno, no un fichero.

pip deja dos marcadores y reconoce los dos. `~`-algo es un renombrado que no
terminó —en Windows un `certo-mcp.exe` retenido lo corta entre el renombrado y
la limpieza, y el paquete queda presente dos veces con dos nombres, uno de
ellos no importable—. `algo.deleteme` es un lanzador que no pudo reemplazar,
junto a un `.exe` huérfano. No toca nada que no lleve `~` o `.deleteme`, y al
`.exe` huérfano lo deja en paz: no es marcador de pip.

**No** reinstala. Correr pip desde dentro de la herramienta ocultaría cuál de
los dos falló, y el motivo de que la instalación se rompiera suele seguir
corriendo: `--repair` nombra qué está reteniendo los ejecutables de certo antes
de listar nada.


### `certo opt`

**Pregunta** — ¿Cuál es el óptimo, exactamente?
**Spec** — `LPSpec`, o `PackingSpec`
**Responde** — el óptimo en racionales exactos, y el **dual**, que en un
empaquetamiento se lee como la carga sobre cada recurso
**Certificado** — `lp_dual`, **sin solver**: aritmética racional
**No establece** — optimalidad entera. Para un ILP el dual certifica la **cota
de la relajación**. Con `integer={"K3"}` —entero en un tipo, fraccionario en
otro— `opt` reporta solo la cota de la relajación y lo dice.

CBC trabaja en punto flotante y devuelve `10.66666656003499` donde la respuesta
es `32/3`. certo resuelve en flotante, **reconstruye racionales y verifica en
`Fraction`**, aceptando solo si la comprobación exacta pasa, así que una mala
reconstrucción se rechaza sola.

Un programa INFACTIBLE vuelve con su rayo de Farkas exacto -- `y >= 0`,
`A^T y >= 0`, `b.y < 0`, tipo `farkas_ray` -- y `mixed` lo conserva cuando la
relajación ya es infactible.

Sobre 500 variables `opt` dice lo que está haciendo, por stderr: el tamaño, la
resolución en flotantes, la reconstrucción exacta -- y, primero, adónde ir si
se estanca (`columns`, `--explore`, `--no-exact`). `CERTO_QUIET=1` lo calla.

`--round`, con un objetivo entero (coeficientes enteros sobre variables
enteras), certifica además `óptimo entero <= floor(LP)` (`>= ceil` si se
minimiza) -- recalculado por `verify` desde la cota dual, nunca leído. Cuando
un punto entero lo alcanza, ESE es el óptimo entero, demostrado.
`--cuts clique` agrega los cortes de clique del grafo de conflictos -- pares de
variables 0/1 que alguna fila del programa prohíbe juntas -- cada uno
registrado con la fila que fuerza cada par que une, y re-derivado por
`verify`. La cota es entonces sobre el óptimo ENTERO, que es lo que un corte
así hizo en una instancia simétrica que branch and bound no cerraba:
`examples/opt_clique_cuts.py`.

```
$ certo verify out/lp.json
VÁLIDO  certificado lp_dual (verificado sin solver)
  [ok] dualidad fuerte exacta (c.x == b.y)  (c.x=25/2 | b.y=25/2)
  aritmética racional EXACTA, sin tolerancias
```

En un programa entero la salida rotula aparte sus dos números -- el punto
entero hallado y la cota de la relajación que certifica el dual -- y
`--top 0` imprime el punto entero completo.

Una minimización se guarda como la maximización de `-c.x`: el `objective`
del payload es ese máximo interno (`-51/4` para un costo de `51/4`), y el
`meta.objective` del resultado es el declarado. El presupuesto de tiempo
cubre también la reconstrucción exacta: pasado él, la respuesta es la de
punto flotante, dicho así -- o, con `--exact-required`, un TIMEOUT.

`--exact-required` rechaza la vuelta a punto flotante: cuando la
reconstrucción racional falla, la respuesta es INCONCLUSA con la comprobación
exacta que falló nombrada, y no se escribe certificado. `--primal a=2/3,b=7/9`
(o un archivo JSON) certifica un óptimo que ya tienes en forma exacta: su dual
se encuentra por holgura complementaria o por el símplex exacto y se
comprueba. Junto a `SATISFIABLE`, `optimality_certified` dice si el óptimo está
demostrado.

`--no-exact` salta la reconstrucción; el certificado queda en punto flotante y
`verify` lo marca como **no citable**.

**Qué dual óptimo.** Un LP degenerado tiene muchos duales óptimos y un
solver devuelve uno de ellos. `--dual-direction both=1,cap=2` (u
`opt(spec, dual_direction={...})`) devuelve el dual óptimo que maximiza la
suma ponderada de los multiplicadores de esas restricciones, encontrado por un
segundo LP exacto sobre los duales óptimos — y el certificado lleva ese
segundo LP, que `verify` reconstruye desde el propio certificado, así que la
elección queda probada maximal, no solo óptima.

**Una variable libre** — `variable("x", None, None)` — se parte como
`x_pos − x_neg`, se certifica el programa partido, y el certificado registra
la partición para que `verify` compruebe que las dos columnas son exactamente
opuestas. Una cota inferior negativa se rechaza: escríbela como un
desplazamiento.

**Qué solver.** Con `certo[numerics]` toda resolución continua —un LP, y la
relajación de un programa entero— corre en **HiGHS** dentro del proceso: 1,3 ms
donde lanzar CBC tardaba 258 en el mismo LP pequeño. Los programas enteros
siguen en CBC, que fue entre 1,5 y 2 veces más rápido que HiGHS en los MILP
medidos. Ninguno se cree: corra el que corra, la ruta exacta reconstruye y
comprueba. Lo que puede cambiar es *cuál* óptimo: en un programa degenerado
los dos devuelven vértices óptimos distintos, así que dos certificados
correctos del mismo valor pueden diferir en `primal` y `dual`. El campo
`backend` del certificado dice cuál corrió, y `CERTO_LP_SOLVER=cbc` devuelve
todas las resoluciones a CBC.

`--target` responde la pregunta que una demostración de existencia tiene de
verdad —*¿se alcanza esta cota?*— y el objetivo viaja en el certificado, así
que `verify` repite la comparación. Quedarse corto es un **aviso sobre un
certificado válido**, no invalidez: el certificado es correcto y la cota es
insuficiente, y son afirmaciones distintas.

`loads=[...]` declara regiones nombradas que el diseño debe respetar, y el dual
las tarifica: ver [Cargas locales](CASES.md#cargas-locales).

**Qué son las filas.** Un empaquetamiento construido desde un grafo puede
decirlo: `graph=` (su lista de aristas), `cliques={ítem: vértices}` y
`edges={recurso: (u, v)}`. certo rechaza entonces un error de traducción al
construir el spec: un ítem que no es clique, un recurso que no es arista, dos
capacidades sobre una arista, el mismo clique dos veces, o un ítem cuyos
recursos no son exactamente las aristas de su clique. El mapa viaja en el
certificado, y `verify` lo contrasta con la **matriz** del propio
certificado, no con el spec, así que una fila editada después se detecta. Los
tres argumentos van juntos o ninguno, porque medio mapa solo comprueba media
traducción. Lo que **no** comprueba es qué cliques deben estar en la
familia, ni las capacidades. Eso corresponde a tu propia reconstrucción del
problema, y conviene mantenerla independiente de certo; `verify` repite este
límite en sus avisos.

Los ítems que no son cliques, o los recursos que no son aristas (un ítem
radial, una capacidad de vértice), se declaran con `not_cliques=[...]` y
`not_edges=[...]`. Declarados, quedan fuera del mapa, el resto se comprueba
con el mismo rigor, y cada verificación dice cuántos quedaron fuera. Sin
declarar, se rechazan igual que antes.

`--gap` sobre un `PackingSpec` reporta `mu*` (la relajación), `nu` (el valor
entero alcanzado) y la distancia entre ambos, como **un** artefacto en vez de
dos corridas que restar: dos ficheros en una carpeta no pueden afirmar que
hablan del mismo empaquetamiento.

Las dos mitades las construye `--gap` mismo, diga lo que diga la bandera
`integer` del spec, porque eso es lo que un gap ES. A un spec que se declara
entero se le construye igualmente su mitad fraccionaria, y `relaxed_for_gap` en
el resultado lo dice en vez de hacerlo callando. (Hasta la 0.11.6 la mitad
fraccionaria se heredaba del spec, así que `integer=True` comparaba el óptimo
entero consigo mismo y reportaba **gap 0** —la conclusión más fuerte que existe
en este dominio— por una combinación de banderas.)

Con `--target`, el número se compara contra `nu` y el resultado lleva `reached`
y `deficit`. Un objetivo no alcanzado **refuta** solo cuando el óptimo entero es
global; por debajo de eso `nu` es un punto que alguien encontró, y «no llegamos»
no es «no se puede llegar». El veredicto distingue los dos casos.

`meta.objective` lleva el óptimo bajo el mismo nombre que usa `opt` para el
mismo número, así que un script lee las dos rutas igual.

**Los dos valores, con su signo.** En una minimización el campo `objective` del
certificado es CANÓNICO -- el máximo del objetivo negado, `-1/8` para un mínimo
de `1/8` -- y el valor declarado está en `declared`. `opt` ahora dice ambos
(`objective_declared`, `objective_canonical`, `sense`), y también la ficha. La
ficha dice además `exact`: un certificado en flotante verifica (`ok`,
`solver_free`) y es `partial` -- no es una constante para citar.

**`--diffuse`: el óptimo menos concentrado.** Entre las soluciones ÓPTIMAS, la
que carga menos su PAR de recursos más cargado, y ese mínimo `t*`, certificado
por el dual de un segundo programa que mantiene el óptimo y acota la carga
conjunta de cada par por `t`. Responde si un soporte óptimo concentrado es de
ESTA solución o de todas -- la hipótesis que necesita un teorema de redondeo.
Los recursos son las filas `<=` con coeficientes no negativos que no están
declaradas como cargas.

**Hipergrafos y triángulos.** Un `HypergraphSpec(edges, problem="matching" |
"transversal", weights)` -- también como JSON -- corre con `opt` (el valor
fraccional con su dual), `mixed --prove-optimal` (el óptimo entero) y, para un
transversal, `cover --minimum`. `certo.hypergraph.triangle_packing(n, edges)` y
`triangle_cover(n, edges)` dan nu(G) y tau(G) de un grafo
(`examples/triangle_numbers.py`, `examples/triangle_cover.json`).

**Un programa como datos, y un certificado atado a él.** `LPSpec.to_data()`
escribe el programa como spec JSON que `load_spec` vuelve a leer -- cotas,
tipos, sentido, objetivo, restricciones, objetivo declarado y cargas, con
números exactos -- así una ida y vuelta no puede perder una cota.
`certo.certificate.same_program(cert, spec)` dice si un certificado LP es de
ESTE programa y nombra lo que difiere: un lado derecho, un coeficiente, el
objetivo, el sentido.

**HiGHS directamente (0.33).** Con `highspy` instalado, cada resolución
continua le pregunta a HiGHS mismo, no a través de PuLP: la BASE óptima va a
la ruta exacta, que resuelve sobre ella antes de redondear nada; los duales
se orientan por dualidad fuerte en cada resolución; el rayo de Farkas de un
programa infactible se busca solo en las filas de un IIS, así que es cero en
el resto; y `mixed --prove-optimal` parte del incumbente MIP de HiGHS --
re-certificado como diseño por `mixed` antes de podar nada -- e informa la
cota de HiGHS como `solver_bound`, la del solver, no la de certo.
`CERTO_HIGHS_DIRECT=0` vuelve a PuLP para todo. `certo.existence.estimate_cliques
(n, edges, ...)` dice qué tan grande sería un LP de cliques -- columnas, no
ceros, la memoria de una expansión densa y una dispersa -- antes de construir
nada.

**El alcance, tipado** *(0.35)*. `meta["scope"]` dice qué estableció la
corrida: `optimum` (exacto, un objetivo no nulo cerrado por el dual),
`feasible` (exacto, y el objetivo es CERO -- un punto que cumple cada
restricción, un presupuesto entre ellas, sin optimizar nada), `bound`
(variables enteras y ningún punto entero que alcance la relajación),
`float_candidate` (no citable) o `infeasible` (un rayo de Farkas). Un objetivo
cero imprimía "EXACT optimum certified", que una docena de sesiones leyó como
el mínimo de un costo; ahora imprime **EXACT FEASIBLE point**, y `verify` dice
lo mismo. `same_program` también ata un `farkas_ray` a su programa, por las
restricciones.

**Números como objetos** *(0.35.1)*. Un resultado exacto lleva
`relaxation` (sentido, valor, por qué) y, en un programa entero,
`integer_solution` (el punto entero, y si es óptimo) e `integer_bound` (la
cota dual, redondeada cuando `--round` la cierra). Las claves `objective`,
`objective_declared` y `bound` se mantienen, y `objective_declared` es la de la
RELAJACIÓN. El certificado lleva su `claim_scope`, que `verify` recalcula, y
una nota elegida por lo que contiene (un punto factible no se describe como
óptimo).

### `certo mixed`

**Pregunta** — …y ¿es realmente óptimo sobre los enteros?
**Spec** — `LPSpec` con variables que llevan `kind="binary"` o `kind="integer"`
**Responde** — un esqueleto discreto de una búsqueda, un LP residual sobre la
parte continua certificado exactamente, y tres números que se mantienen
separados
**Certificado** — `mixed_design`, **sin solver**: aritmética exacta
**No establece** — que la elección discreta fuera óptima, salvo que `achieved`
alcance `bound`. Cuando no lo hace, el banner dice **LA OPTIMALIDAD GLOBAL NO
SE AFIRMA**.

| | Qué es |
|---|---|
| **achieved** | lo que esta construcción alcanza. Exacto, y una cota **inferior** genuina del óptimo verdadero, porque la cosa existe |
| **conditional** | lo mejor que la parte continua puede hacer **con este esqueleto**, del dual exacto del LP residual |
| **bound** | la relajación sobre **todos** los esqueletos: una cota **superior** |

Cuando `achieved` alcanza `bound`, la optimalidad global del MILP queda
certificada gratis.

Tres niveles viajan con el certificado, nombrados: `feasible`,
`conditional_optimum`, `global_optimum`.

`--freeze mi_solucion.json` acepta un esqueleto de HiGHS, Gurobi, algo a medida
o una persona. Se redondea y comprueba exactamente igual que cualquier otro,
así que de dónde vino no cambia nada de lo certificado —y que vino de fuera
queda registrado. Exigir que el CBC de certo reprodujera una construcción que
ya existe pondría los límites de certo por delante de ella.

Tratamiento completo en [Casos trabajados](CASES.md#diseños-mixtos).

**Tu incumbente, y progreso (0.34).** `--prove-optimal --incumbent FILE`
parte de un diseño que ya tienes -- `{var: valor}`, `{"assignment": {...}}` o
un certificado `mixed_design` -- re-certificado por `mixed` antes de podar
nada; `--progress` imprime nodos, nodos abiertos, incumbente y cota a lo más
una vez por segundo. Ambos son `prove_optimal`, `incumbent` y `progress` en
`certo.api.run("mixed", spec, ...)`. Un nodo cuesta ahora la mitad que antes
en el empaquetado de 1048 columnas (0.45 s): un LP residual reconstruía un
conjunto por coeficiente, y la comprobación exacta probaba dos variantes del
dual innecesarias.

### `certo bisect`

**Pregunta** — ¿Dónde está el umbral de esta constante?
**Spec** — `BisectSpec`
**Responde** — el par que acota el umbral, cada lado certificado
**Certificado** — `bisect`; la libertad de solver depende de sus hijos
**No establece** — monotonía en el parámetro. Se **supone**; se comprueban los
extremos y se avisa si se portan mal, pero la monotonía misma no se demuestra.

`build(t)` puede devolver un **`CNFSpec`**, no solo un `Spec`, y así es como
`bisect` responde *«¿cuál es el conjunto más pequeño que arregla esto?»* — los
mínimos vértices que borrar, cláusulas que quitar, aristas que eliminar. Para un
`CNFSpec`, «se cumple» significa **UNSAT**: no existe objeto de ese tamaño. Ver
[**El conjunto más pequeño que arregla esto**](CASES.md#el-conjunto-más-pequeño-que-arregla-esto).

Úsalo en vez de un bucle sobre `cases`. Un `for k in ...` que pare en el primer
SAT lee `unknown_solver` como `unsat` y reporta un umbral que no lo es; dos
personas escribieron exactamente eso con un día de diferencia y las dos
obtuvieron un número falso. `bisect` lleva tres estados y se detiene ante el
sondeo inconcluso en vez de elegir un lado.

Un umbral real vuelve con la forma cerrada que sugieren sus dígitos -- `2`,
`sqrt(2)`, `(1 + sqrt(5))/2` -- en `meta["closed_form"]`, rotulada como
CONJETURA: el certificado certifica el intervalo y nada más. Demostrar la
forma cerrada es un `prove` en ese valor.

### `certo bounds`

**Pregunta** — ¿Es cierta esta desigualdad numérica? (`e`, `log`, `π`, `ζ`)
**Spec** — `BoundSpec`
**Responde** — un encierro riguroso en racionales exactos, y si resuelve la
afirmación
**Certificado** — `ball`, **sin solver para la afirmación**; el intervalo mismo
necesita el spec y el mismo backend
**No establece** — que una cantidad sea no nula cuando de hecho es cero. Ningún
encierro lo demostrará nunca, y quedarse sin precisión se reporta como
`resource_exhausted`, no como refutación.

`prove` y `farkas` son exactos pero algebraicos. En cuanto una demostración
dice "esta constante está por debajo de 0.4" y la constante lleva `e` o `ζ`,
ninguno la ve, y "lo calculé y salió 0.397" no es una afirmación sobre nada. Un
encierro sí.

```
$ certo bounds examples/bounds_constant.py
DEMOSTRADO  [unsat]
  el valor es < 0.866 -- establecido rigurosamente a 64 bits
  encierro: [0.8652559794322651, 0.8652559794322651]  ancho 3.062e-19
```

**La precisión es el presupuesto de trabajo**, exactamente como `rlimit` lo es
para Z3: la búsqueda empieza en `prec` bits y duplica hasta que el encierro
resuelve la afirmación. La aritmética de bolas pierde exactitud en las
cancelaciones, así que cuánta precisión necesita una expresión es una propiedad
de la expresión, no de la respuesta.

**Los flotantes se rechazan.** `0.1` no es un décimo, es
`3602879701896397/2^55`, y un encierro construido a partir de él sería
perfectamente riguroso sobre el número equivocado. Así que
`value=lambda m: m.pi * 0.5` lanza y `m.pi * m("1/2")` está bien. Es la única
forma en que la garantía podría perderse en silencio, así que es lo único que
detiene la ejecución.

| Backend | Cubre |
|---|---|
| `python-flint` (Arb) | todo lo de abajo, más `gamma`, `lgamma`, `digamma`, `zeta`, `erf`, `erfc`, las inversas e hiperbólicas |
| `mpmath.iv` | `exp`, `log`, `sqrt`, `sin`, `cos`, `tan`, `gamma` |

El backend queda registrado, porque una cota vale lo que vale lo que la
produjo. Pedirle `zeta` a `mpmath.iv` lo dice en vez de caer a una evaluación
no rigurosa.

Omite `claim` para **medir** en vez de decidir.

### `certo order`

**Pregunta** — ¿DECAE este término en `n`, o es Θ(1)?
**Spec** — `OrderSpec`
**Responde** — el exponente principal, y los términos agrupados por exponente
**Certificado** — `asymptotic`, **sin solver**: aritmética exacta
**No establece** — la constante. `≍` esconde un factor, así que un término
Θ(1) con coeficiente 1e-9 puede estar perfectamente bien en la práctica.

Hay errores que no son infactibilidades. Un usuario tenía
`5|k| W C² / (u³ d² p¹⁰)` con `d ≍ n²`, `C ≍ n`, `|W| ≍ n²`, y preguntaba si
decae. No decae —es **Θ(1)**— y ese error era invisible para Lean *y* para
`certo prove`, por la misma razón: es una factibilidad que no mejora con `n`,
así que un solver al que preguntas "¿es satisfacible?" dice que sí para
siempre, correctamente, mientras la cota en la que vive nunca mejora.

```
$ certo order examples/order_decay.py --expect decays
REFUTADO  [sat]
  REFUTADO: afirmaste que decae, y es Theta(1) -- el exponente principal en n
  es 0
```

Lo que lo hace certificado y no cálculo es que **la sustitución queda
escrita** en vez de hecha en la cabeza de alguien, y que la agrupación es
exacta: dos términos que comparten el exponente superior y cuyos coeficientes
se cancelan realmente se cancelan.

No puedes dividir por una suma —`1/(x + y)` tiene un orden que depende de cuál
domine— y un símbolo sin entrada en `orders` es un **error**, no un supuesto.

**`relations=` deriva los exponentes en vez de pedirlos.** Seis números
sacados mentalmente de `|E| <= Lmass`, `C >= n`, `d' >= C(n,2)` son seis
ocasiones de equivocarse, y una entrada mal da una respuesta limpia y falsa:

```python
OrderSpec(expression=..., orders={},
          relations=["E ~ n**2", "tC ~ 1", "Lmass ~ E * tC",
                     "C ~ n", "dp ~ C**2"])
```

Cada relación es **lineal en los exponentes** —`E ~ n**2` es `exp(E) = 2`,
`Lmass ~ E * tC` es `exp(Lmass) = exp(E) + exp(tC)`— así que el sistema es un
programa lineal, resuelto exactamente. La variable de crecimiento queda fijada
en uno: es la escala, no una incógnita.

**Refusa en vez de adivinar.** El núcleo de Laurent necesita un número por
símbolo y un intervalo no lo es, así que unas relaciones que dejan un símbolo
acotado por un solo lado se refusan nombrando el intervalo: `Lmass en
[1, +inf)` dice qué cota falta, y *no se puede inferir* no lo dice.

Alias: `certo asymptotics`, `certo decays`.

### `certo reduce`

**Pregunta** — Esto es simétrico. ¿Puedo resolver una variable por órbita?
**Spec** — `SymmetrySpec`
**Responde** — las tres hipótesis del argumento de promediado, comprobadas, más
el programa cociente
**Certificado** — `symmetry_reduction`, **sin solver**
**No establece** — de dónde salió el grupo. nauty lo calcula, un paper lo
enuncia, tú lo escribes.

Cinco ejemplos de este repositorio empiezan con un programa simetrizado, y el
paso que los lleva ahí siempre es alguna versión de *"promediando sobre el
grupo de automorfismos, puede suponerse una solución óptima constante en cada
órbita"*. Todo lo que viene después está certificado; esa frase no lo estaba, y
carga peso: **si el grupo está mal, el programa reducido es otro programa** y
cada número posterior es sobre otra cosa.

El argumento tiene exactamente tres hipótesis, y dado un conjunto generador las
tres son comprobaciones finitas:

| Hipótesis | La comprobación | Por qué hace falta |
|---|---|---|
| la acción permuta las variables | cada generador es una biyección | si no, no hay grupo |
| el conjunto de restricciones es invariante | σ(fila) es una fila, mismo sentido, mismo lado derecho, mismas cotas | para que toda imagen de un punto factible sea factible |
| el objetivo es invariante | `c[σ(v)] = c[v]` | para que el promedio tenga el mismo valor |

Un generador que falle cualquiera se **rechaza por nombre**. Un grupo
equivocado no da una reducción más débil, da una equivocada. Un grupo *menor*
siempre es correcto y solo menos útil.

`--parametric` hace la misma pregunta sobre una **familia**: órbitas cuyas
multiplicidades son polinomios, filas que existen solo bajo condiciones
declaradas, y regímenes derivados en vez de listados. Ver
[Simetría paramétrica](CASES.md#simetría-paramétrica).

### `certo quotient`

**Pregunta** — Tengo una partición de este programa. ¿El cociente tiene los
mismos valores alcanzables?
**Spec** — `EquitableQuotientSpec`
**Responde** — los datos de clase, ambas regularidades, y los dos mapas
**Certificado** — `equitable_quotient`, **sin solver**: conteo exacto
**No establece** — que la partición sea la que usa tu argumento. Eso lo afirma
el spec.

Donde `reduce` comprueba un argumento de promediado, esto comprueba una
*equivalencia constructiva*: `Proj` lleva un punto del programa físico al
cociente y `Lift` vuelve, y el certificado lleva ambas regularidades
—`N_i · H_ij = M_j · B_ij`— en vez de una, porque son números distintos y
confundirlos da una respuesta equivocada con confianza.

### `certo matrix`

**Pregunta** — ¿Cuál es el rango, el determinante o la forma de Smith de esta
matriz entera — exactamente? ¿Y la inercia de una simétrica: es PSD?
**Spec** — `MatrixSpec`
**Responde** — rango, determinante, forma normal de Hermite o de Smith, con las
transformaciones unimodulares **y sus inversas**; o la inercia, por congruencia
**Certificado** — `integer_matrix`, **sin solver**: multiplicación de matrices
enteras; `symmetric_inertia` para `inertia` y `psd`, dos productos racionales
**No establece** — que la matriz que escribiste sea la matriz de la que habla
tu paper. La matriz de incidencia correcta, la base correcta, la orientación
correcta: eso lo afirma el spec, y es exactamente donde un cálculo deja de ser
sobre la matemática.

```
U · A = H          U unimodular, H en forma normal de Hermite
U · A · V = S      U, V unimodulares, S la forma normal de Smith
```

Cada afirmación se vuelve una multiplicación:

| De | Se sigue |
|---|---|
| `U · U_inv = I` | det(U) es +1 o −1, y nada más |
| `U · A = H` | A y H generan el mismo retículo de filas |
| H escalonada con r pivotes | rango(A) = r, porque U es invertible sobre ℤ |
| la diagonal de H | \|det A\|, y con el signo de det(U), det A |
| S diagonal, sᵢ \| sᵢ₊₁ | los factores invariantes, o sea la torsión de ℤⁿ / A ℤᵐ |

**El signo es la parte interesante.** `U · U_inv = I` fija la magnitud de
det(U) y no dice nada sobre cuál signo —y ese signo *es* el signo de det(A).
Recalcularlo sobre ℤ costaría lo que cuesta la eliminación. No hace falta:
det(U) ya se sabía ±1, y esos dos son distintos módulo cualquier primo impar,
así que un determinante de U módulo un primo de tamaño de palabra lo zanja. No
probablemente — **exactamente**, porque solo había dos candidatos.

`rows` y `cols` seleccionan una submatriz primero, así que un **menor** es la
misma pregunta sin maquinaria aparte. Las entradas deben ser enteras: `2.5` se
rechaza en vez de redondearse. El rango se decide contando pivotes, no
comparando un valor singular contra un épsilon —sobre ℤ no hay épsilon que
elegir ni que defender.

`certo lint` avisa antes de que Smith corra: 10 000 entradas es una nota,
40 000 un aviso. Un Smith de 64×64 tarda unos 2 segundos; uno de 80×80, unos 6.

**Inercia, y si es PSD.** `question="inertia"` toma una matriz *simétrica* de
*racionales* exactos —enteros, `Fraction`, o `"3/7"`— y responde con una
congruencia:

```
S · A · Sᵀ = D      D diagonal
S · S_inv  = I      así que S es invertible
```

Por la ley de inercia de Sylvester, los signos de `D` son el número de
autovalores positivos, negativos y nulos de `A`, y comprobarlo son dos
productos racionales: certificado `symmetric_inertia`. `question="psd"` hace la
pregunta de sí o no: **PROBADO** con la congruencia, o **REFUTADO** con un
vector `x` donde `xᵀAx < 0`, que se comprueba por sí solo. Una matriz sin
pivote útil, como `[[0,1],[1,0]]`, se resuelve sumando una fila y columna a
otra en vez de rendirse. `rows` selecciona una submatriz principal; un
flotante se rechaza.

Para decenas de miles de matrices, `certo.inertia.signature(rows)` devuelve los
mismos tres números, **exactos** y sin certificado: eliminación sin
fracciones, unos 3,5 ms a 20×20 y 11 ms a 32×32, sin límite de tamaño. Es
exacto pero no comprobable por separado: cuando uno de esos números importa,
pídeselo a `certo matrix` y cita ese certificado.

### `certo cone`

**Pregunta** — ¿Es este cono regular, de altura uno, y subdividirlo es
crepante?
**Spec** — `ConeSpec`
**Responde** — primitividad por generador, la multiplicidad, el funcional de
altura `u` con `⟨u,v⟩ = 1`, y la discrepancia `⟨u,w⟩ − 1` de cualquier rayo que
nombres
**Certificado** — `toric_cone`, **sin solver**: determinante y resolución
exactos
**No establece** — la geometría. Que multiplicidad uno dé una carta lisa, que
discrepancia cero dé una modificación crepante, que una fibra sea SNC o
reducida: eso son teoremas sobre variedades, y un certificado que los afirmara
en silencio sería la sustitución que este proyecto existe para rechazar.

**El retículo se declara, nunca se adivina, y cambia la respuesta.** Una celda
real con generadores `(4,0,0,0)`, `(2,2,0,0)`, `(2,0,2,0)`, `(1,1,1,1)` tiene
multiplicidad **16** leída en `ℤ⁴` y **1** leída en el retículo en el que sus
generadores son primitivos. Ninguna es un error. Una multiplicidad leída sin su
retículo es media frase, y `verify` lo dice siempre.

**`crepant` es una pregunta sobre lo que una subdivisión añade.** La
discrepancia de un generador es cero *por construcción* dondequiera que exista
un funcional de altura —eso es lo que dice `⟨u,v⟩ = 1`. Sin subdivisión
nombrada la respuesta es `None` y no un `True` vacuo.

Un cono no simplicial igual recibe respuesta: la multiplicidad ausente se
registra con su razón, en vez de rechazar el certificado y perder las otras
tres cantidades.

### `certo columns`

**Pregunta** — ¿Cuál es el óptimo de un LP sobre *todas* las cliques de este
grafo — sin listarlas?
**Spec** — `CliqueLPSpec`
**Responde** — el óptimo exacto, las cliques del soporte con sus valores, y el
dual exacto de cada fila de arista
**Certificado** — `clique_lp`, **sin solver**: aritmética racional, y la
búsqueda de precios corrida de nuevo
**No establece** — nada sobre el programa entero. Esto es el LP sobre las
cliques; su contraparte entera es `mixed --prove-optimal` con las cliques como
columnas explícitas. Y que el grafo sea el que querías es afirmación del spec.

    CliqueLPSpec(edges=[(0, 1), (0, 2), (1, 2), (2, 3)],
                 problem="partition", weight={"constant": 1}, min_size=2)

Una columna por clique `Q` con `|Q| >= min_size` (y `|Q| <= max_size` si se
da: solo aristas y triángulos, por ejemplo), una fila por arista, y un
peso lineal en los conteos: `w(Q) = a|E(Q)| + b|Q| + c` desde `weight`
`{edges, vertices, constant}`.

**También se certifica una partición que no puede existir.** Con
`min_size > 2` las aristas ya no son columnas, y puede que no exista
partición. Lo decide una fase uno: una columna artificial por arista, y
columnas generadas de la misma manera. Si su óptimo es positivo, su dual es un
vector de Farkas `y` con `r·y > 0` y ningún clique permitido que sume más de
cero en él. El verificador comprueba esa segunda parte repitiendo la búsqueda
de pricing sobre toda la familia, y la respuesta es `UNSATISFIABLE` con ese
certificado.

| `problem` | Programa |
|---|---|
| `packing` | max `Σ w(Q) x_Q`, la carga de cada arista `<= rhs` |
| `cover` | min, la carga de cada arista `>= rhs` |
| `partition` | min, la carga de cada arista `= rhs`; con `min_size > 2` puede ser infactible, y eso se certifica |

**Por qué necesita su propio certificado.** `opt` certifica un LP cuyas
columnas recibió. Aquí las columnas son implícitas, y el LP que se resuelve
tiene solo las que se generaron. Lo que hace de su óptimo el óptimo sobre
*todas* las cliques es una afirmación sobre cada clique que no se generó:
ninguna tiene costo reducido positivo frente al dual exacto `z`. Con eso, la
dualidad débil cierra el argumento sin que el certificado liste ninguna otra
columna.

**El oráculo se vuelve a correr, no se cree.** «Ninguna clique tiene costo
reducido positivo» lo decide una búsqueda exacta sobre las cliques en un orden
fijo, podada por una cota válida para toda extensión de una clique parcial.
`verify` corre la misma búsqueda con el `z` del certificado y debe obtener la
misma respuesta —el mismo mayor costo reducido, la misma clique, el mismo
número de nodos— o rechaza.

**Cuándo usarlo.** Medido sobre un grafo split de 30 vértices y 1048 cliques:
listarlas todas para `opt` tardó 0,5 s, y `columns` 2,3 s. Para unos cientos o
unos miles de cliques `opt` es igual de rápido; `columns` es para los grafos
donde listar es el problema. Contrastado con el LP explícito en 84 grafos
aleatorios de los tres problemas, sin ninguna diferencia.

Una arista que no está en ninguna clique permitida hace infactible un `cover`,
y se nombra. Una `partition` con solo cliques mayores puede no tener punto
factible; probarlo requiere un certificado de Farkas sobre columnas
implícitas, y se rechaza en vez de adivinarse.

### `certo profile`

**Pregunta** — ¿Cómo responde el óptimo cuando UNA capacidad va de `lo` a
`hi` — la función entera, no un valor?
**Spec** — `ProfileSpec`
**Responde** — la `f(t)` afín a trozos, sus quiebres, el dual que acota cada
tramo y la fuente que alcanza cada quiebre
**Certificado** — `capacity_profile`, **sin solver**: aritmética racional
exacta
**No establece** — que las columnas sean todas las columnas, ni que las filas
signifiquen lo que su nombre sugiere. Un perfil es una afirmación sobre el
conjunto de columnas que declara; si vinieron de un grafo, esa traducción es
una obligación aparte que esto no salda.

**No es `parametric`.** Aquél certifica una *cota* para una familia cuyo
parámetro está en los datos, `A(p)`, `b(p)`, `c(p)`. Éste certifica una
*función* de una capacidad, y la respuesta es cóncava, afín a trozos, con
quiebres.

**Por qué decide en vez de acotar.** Tres hechos finitos dan una afirmación
sobre un continuo. La factibilidad de un dual es `Aᵀy ≥ c`, que no menciona
ninguna capacidad — así que **un dual acota todo `t` de su tramo a la vez**.
Dos fuentes en los extremos alcanzan el tramo entero, porque interpolarlas es
factible en la capacidad interpolada y su valor es la interpolación. Y los
tramos ordenados, compartiendo extremos, cubren el dominio. Cota más
alcanzabilidad más cobertura es una igualdad.

**Para qué sirve.** `f(1)` es el óptimo ordinario; la forma cerca de `t = 0`
es lo que un óptimo solo tira. Dos piezas cordales pueden ser el mismo grafo
con el mismo gap, y repetir una por una interfaz deja el gap acotado mientras
repetir la otra lo hace crecer — la diferencia está en el perfil, no en el
valor.

**Tú aportas los quiebres, los duales y las fuentes.** Encontrarlos es
programación paramétrica y puede hacerlo cualquier solver; `α`, `β` y cada
valor se recomputan aquí desde las columnas. Un perfil cuyos tramos dejen un
hueco, cuyo dual no cubra una columna, cuya fuente sobrecargue una fila o cuya
cota no se encuentre con su fuente se **rechaza sin certificado** — un perfil
que no se sostiene no es un perfil más pequeño.

### `certo semigroup`

**Pregunta** — ¿Es este punto reticular una combinación entera no negativa de
estos generadores, y es normal el semigrupo?
**Spec** — `SemigroupSpec`
**Responde** — si el semigrupo es puntiagudo, con la graduación que lo prueba;
si el sistema de generadores es minimal, nombrando los redundantes; y por cada
punto, la pertenencia al cono, al grupo y al semigrupo
**Certificado** — `affine_semigroup`, **sin solver**: aritmética entera y
racional exacta
**No establece** — que el semigrupo **sea** normal. Un testigo refuta la
normalidad; establecerla es decidir la pertenencia de cada punto reticular del
cono, que es para lo que existe Normaliz. `normal` es nulo por construcción.

**El hueco que cubre.** `cone` responde sobre el cono *racional*. Un semigrupo
es lo que de verdad se alcanza *sumando*, y la diferencia entre ambos es
exactamente donde vive la normalidad. Para `S = ℕ(1,0) + ℕ(1,1) + ℕ(1,3)`, el
punto `(1,2)` está en el cono, está en el grupo — que es todo `ℤ²` — y **no**
está en el semigrupo. Esos tres hechos juntos refutan la normalidad, y cada
uno es aritmética.

**Por qué toda búsqueda termina.** Un semigrupo puntiagudo lleva una
graduación: un funcional `u` con `⟨u,aᵢ⟩ ≥ 1` en cada generador. Entonces toda
representación `v = Σ cᵢaᵢ` con `cᵢ ≥ 0` cumple `Σ cᵢ ≤ ⟨u,v⟩`, así que la
búsqueda es sobre un conjunto finito cuyo tamaño se **calcula, no se supone**,
y la cota viaja en el certificado. `verify` rehace la búsqueda en vez de
creérsela — que es lo que cuesta una respuesta negativa, y por lo que
significa algo.

**Un punto fuera del cono lleva un funcional separador**, no una promesa. `y`
con `⟨y,aᵢ⟩ ≤ 0` en cada generador y `⟨y,v⟩ > 0` es un vector, comprobado con
`k+1` productos escalares, en lugar de afirmar que una búsqueda fue exhaustiva.

**No ser puntiagudo es una respuesta, no un fallo — y lleva su prueba.** Sin
graduación ninguna búsqueda aquí es finita, así que el comando lo dice y
devuelve `out_of_theory`, con el certificado que *sí* puede establecer. «No es
puntiagudo» viene con enteros no negativos, no todos nulos, que combinan los
generadores en cero, comprobado con una multiplicación. Si no se encontró ni
eso ni una graduación, `pointed` es `null`: sin decidir, que no es lo mismo que
no. Antes de 0.17 decía `false` siempre que no se encontraba graduación, sobre
conos que sí la tenían.

**Con `certo[polyhedra]` estas preguntas se deciden en vez de buscarse.**
pycddlib da las facetas del cono de forma exacta, y con ellas el cono es
puntiagudo o no lo es, un punto está en el cono o una faceta que viola es el
separador, y la graduación es la de menor grado máximo, por un LP exacto.
Medido sobre conos aleatorios: la búsqueda por subconjuntos graduó 77 de 140
conos puntiagudos y las facetas los 140; con 26 generadores en dimensión 5 la
búsqueda se rindió ante un punto de fuera tras doce segundos, y las facetas lo
decidieron en una centésima. Nada de lo que devuelve se cree: cada vector se
comprueba con los mismos productos escalares que sin él, así que puede costar
una respuesta, nunca hacerla falsa. pycddlib solo trae *wheels* para Windows;
en Linux y macOS se compila contra cddlib y GMP (`apt install libcdd-dev
libgmp-dev`, `brew install cddlib gmp`). `certo doctor` dice cuál se usa, y
también el campo `backend` del certificado.

**Un sistema minimal propuesto se *decide*, no solo se refuta.** Dale un
conjunto en `hilbert` y certo resuelve si es el sistema minimal de generadores
de `S` — la única afirmación positiva de este comando. Para un semigrupo
puntiagudo ese conjunto es único y es exactamente el de los elementos
irreducibles no nulos, así que lo zanjan tres preguntas acotadas: cada
elemento está en `S`, cada elemento es irreducible, y cada generador es
alcanzable desde el conjunto propuesto. Las dos inclusiones son la igualdad.
`h` es reducible exactamente cuando algún generador `a` cumple `h − a ∈ S` y
`h − a ≠ 0`, que son `k` preguntas de pertenencia un peldaño más abajo en la
graduación — y un elemento reducible vuelve con la descomposición, porque «no
irreducible» es una afirmación.

**Inalcanzable e indecidible son respuestas distintas.** Un cero en el
conjunto propuesto rompe la graduación y nada por debajo termina; eso se
reporta como `None`, nunca como «no genera».

**Perfiles, y la respuesta de cada punto.** `profiles={"q": {"point": [None,
99], "up_to": 10}}` pide el MENOR valor de la coordenada libre con el punto en
S: cada valor menor excluido (cada uno una búsqueda rehecha), el mínimo una
pertenencia. `meta["points"]` del resultado dice `member`, `not_member` o
`undecided` para cada punto -- el estado de la ejecución es una palabra para
muchas preguntas -- y el alcance dice qué es el semigrupo: CONTEOS, una
combinación de vectores generadores, no un objeto físico construido con ellos.
La búsqueda respeta el presupuesto de tiempo y se detiene como `undecided`,
nunca como "no".

### `certo range`

**Pregunta** — ¿Hasta dónde llega esta variable — el intervalo entero, no un
punto?
**Spec** — `Spec`, con `--var` nombrando la variable
**Responde** — el `min` y el `max` racionales exactos sobre el régimen, cada
uno con la combinación no negativa de hipótesis que lo da
**Certificado** — `variable_range`, **sin solver**: sumar fracciones
**No establece** — nada sobre la **afirmación** del spec, que nunca se lee.
Esto acota la variable sobre las hipótesis: el régimen, no el teorema.

`check --hypotheses-only` exhibe un *punto*. Eso responde si el régimen está
habitado y nada más, y un usuario que necesitaba `a <= 1/3` obtuvo `a = 0` y
dedujo el resto a mano.

```
$ certo range examples/variable_range.py --var a
SATISFACIBLE  [sat]
  a recorre [0, 1/3], y ese es el intervalo entero -- no un punto suyo
  a <= 1/3
    cheb x 1/3
```

Los multiplicadores **son** la prueba: `1/3` por la fila `3a - 1 <= 0` da
`a <= 1/3`, y la dualidad LP dice que ninguna combinación da una más ajustada.

**Las variables son libres.** Un régimen no es un empaquetamiento —`a` puede
ser negativa— y un dual derivado bajo `x >= 0` certificaría una cota que no
vale. La restricción dual es una igualdad justo por eso.

**Un extremo no acotado lleva un rayo, o no queda establecido.** `max x` sobre
un poliedro es no acotado exactamente cuando el poliedro es no vacío *y* alguna
dirección `d` cumple `A d <= 0` con `d[x] > 0`: desde cualquier punto factible
puedes caminar por `d` para siempre. Ese `d` viaja en el certificado y `verify`
lo camina contra cada fila.

Sin él, `unbounded` es una palabra y no una afirmación — y eso fue hasta 0.11.2.
Un payload editado para decir `unbounded` verificaba tan contento, y `[0, 1]`
volvía como `[0, +inf)`: el único extremo sin evidencia adjunta era el único que
nadie miraba. Un certificado emitido antes de 0.11.2 con un extremo no acotado
no verifica, porque afirma algo de lo que nunca llevó la evidencia.

**Un régimen vacío es su propia respuesta, no un intervalo infinito.** Sobre un
régimen vacío toda dirección es no acotada, y leer eso como *la variable recorre
todo* es el error de aspecto permisivo, así que la habitación se pregunta
primero — y un rayo sobre un poliedro vacío no establece nada, que es por lo que
se comprueban ambas mitades.

**Una fila estricta que ata deja el extremo abierto**: `a < 1/3` y `a <= 1/3`
tienen el mismo supremo y solo uno lo contiene.

Solo hipótesis lineales. Una no lineal se refusa por nombre en vez de
descartarse, porque descartarla *ensancharía* el rango — equivocado en la
dirección que parece segura.

### `certo covering`

**Pregunta** — En cada punto de esta caja donde se cumplen las condiciones,
¿se cumple alguna de estas obligaciones?
**Spec** — `CoveringSpec`
**Responde** — las hojas de una partición de la caja, cada una con su razón
(una obligación que mantiene su signo en toda la hoja, o una condición negativa
en ella), las hojas que quedan sin resolver, o un punto donde se cumplen todas
las condiciones y fallan todas las obligaciones
**Certificado** — `conditioned_cover`, **sin solver**: los coeficientes de
Bernstein y la teselación, recalculados
**No establece** — nada fuera de la caja, ni para una obligación que no está
en la lista. Una hoja probada por una obligación queda probada en TODA la hoja,
lo que es más de lo necesario; una hoja sin resolver se lista, y el enunciado
vale solo en las demás.

La forma que los usuarios mantenían en código propio: un dominio físico
(condiciones `g >= 0`, un selector, hipótesis), obligaciones suficientes
alternativas (`F > 0` aquí, `U >= 0` allá), miles de hojas y su exhaustividad.
certo divide la caja por su lado más ancho hasta que una razón se cumple o se
agota `subdivide`. Las hojas TESELAN la caja -- cada una dentro de ella,
interiores disjuntos dos a dos, volúmenes que suman el de la caja -- así que
las hojas cerradas cubren cada punto, fronteras incluidas. `leaves=[{...},
...]`, tu propia partición, es el corte inicial, y se comprueba que tesele la
caja como el resto.

### `certo cycle`

**Pregunta** — ¿Depende este parámetro de sí mismo — y puede cerrar el ciclo
siquiera?
**Spec** — `CycleSpec`
**Responde** — la cadena, la clase de crecimiento de cada paso, y la única
comparación que la cierra
**Certificado** — `dependency_cycle`, **sin solver**: aritmética de clases
**No establece** — que tus clases de crecimiento sean las reales. Que `k`
crezca como una torre lo dice tu lema; esto comprueba lo que se sigue de ello.
Y un ciclo que esta vía no refuta vuelve como *no establecido*, nunca *no hay
ciclo*.

Tres líneas inocentes, ninguna de las cuales menciona un ciclo:

```
k     >= tower(1/delta)        la cota del lema de regularidad
rho   <= K / (3 k**2)          lo que deja el conteo grueso
delta <= rho                   Chebyshev
```

Lo hay —`delta -> k -> rho -> delta`— y componer las cotas da
`delta <= K/(3 tower(1/delta)**2)`, cuyo lado derecho se anula más rápido que
cualquier potencia de delta.

```
$ certo cycle examples/dependency_cycle.py
DEMOSTRADO  [unsat]
  el ciclo delta -> k -> rho -> delta no puede cerrar: ningún delta positivo
  lo sobrevive
```

**La clase es el argumento, no un sustituto suyo.** Encontrarlo a mano obliga a
inventar un suplente que un solver pueda ver —`k >= 1/delta` fue el que se
usó— que demuestra algo estrictamente más débil y deja la torre sostenida en
prosa.

**La monotonía se rastrea.** `rho <= K/(3k**2)` acota rho por arriba solo
porque el mapa *decrece* en `k`, y lo disponible es una cota inferior de `k`.
Una arista cuyo lado disponible no sostiene la dirección necesaria se **refusa
por nombre**: componerla igualmente podría declarar vacío un régimen vivo, que
es el único error que esto no debe cometer.

La escalera es `const < poly(d) < exp < tower`, y `exp` de un argumento que *se
anula* es una constante y no crecimiento — reclamar un nivel ahí cerraría un
ciclo que no cierra.

### `certo solve`

**Pregunta** — ¿Qué resuelve exactamente este sistema lineal — y si nada lo
hace, por qué?
**Spec** — `LinearSystemSpec`
**Responde** — la solución sobre ℚ o ℤ, una base del núcleo cuando está
indeterminado, o una obstrucción cuando no hay ninguna
**Certificado** — `linear_system`, **sin solver**: un producto matriz-vector
**No establece** — que la solución sea **no negativa**, ni sobre ℚ que sea
**entera**. Una solución racional de las ecuaciones de un empaquetamiento no es
un empaquetamiento.

El certificado es casi vergonzoso: es la solución, y comprobarlo es un
producto. Ese es el punto. Un número de una biblioteca numérica es un número
del que *fiarse*; `x` con `A` y `b` al lado es un número que se **multiplica**
—y contra el sistema que se *enunció*, no contra el que alguien recuerda haber
enunciado.

**Lo irresoluble también se certifica:** `y` con `y·A = 0` y `y·b ≠ 0`, que es
una operación de fila que la eliminación ya hizo, guardada en vez de tirada.

**Lo indeterminado no se redondea a "una solución".** Una solución particular
más una base del núcleo dice cuál es el *conjunto* solución. Reportar un punto
de un subespacio afín como si fuera la respuesta es como desaparece un
parámetro libre de un texto.

**Sobre ℤ decide la forma normal de Smith**, y "no hay solución entera" es una
respuesta distinta de "no hay solución". La matriz de incidencia
arista-triángulo de `K₄` con `y` todo unos da `(½,½,½,½)` sobre ℚ y *nada*
sobre ℤ, bloqueada por el último factor invariante.

**Divisibilidad (0.34).** Un `DivisibilitySpec(pieces={nombre: [elementos]},
target=[elementos] o {elemento: k})` arma la matriz de incidencia por ti y
corre `solve` sobre Q y sobre Z. "Q sí, Z no" viene con su OBSTRUCCIÓN: pesos
en los elementos bajo los cuales cada pieza suma un entero y el objetivo no
(`examples/divisibility_triangles.py`: las aristas de K4 por triángulos, 1/2).
Se admiten multiplicidades negativas -- es la pregunta del retículo; una
descomposición no negativa es `cover` o `exists`.

### `certo parametric`

**Pregunta** — Lo comprobé para `p = 5..12`. ¿Vale para TODO `p`?
**Spec** — `ParametricSpec`
**Responde** — una cota demostrada para toda la familia, desde un solo dual
**Certificado** — `parametric_bound`, **sin solver**: expandir y leer signos
**No establece** — nada por debajo del suelo, nada sobre un óptimo entero, y
nada en absoluto si falla. El test de desplazamiento es **suficiente y no
necesario**, así que un fallo significa *no establecido por esta vía*, nunca
*falso* —y **no se emite certificado**, porque una vía que no funcionó no es
una cota.

Para un programa lineal cuyos datos son polinomios en un parámetro, la dualidad
débil está disponible simbólicamente: cualquier `y ≥ 0` con `A(p)ᵀy ≥ c(p)` da
`opt(p) ≤ b(p)·y` para todo `p` a la vez.

```
$ certo parametric examples/parametric_bound.py
DEMOSTRADO  [unsat]
  para todo p >= 10, el óptimo es como mucho 1/6*p^2 + 1/6*p - 2/3
  y eso es todo valor con p >= 10 -- no una muestra de ellos
```

Y no es floja: en `p` = 10, 11, 15, 30 la cota iguala al óptimo. **Un dual,
leído de una sola instancia resuelta en `p = 10`, da el óptimo exacto para todo
`p` por encima.**

certo no busca `y`. `certo opt` sobre una instancia te da uno; lo que esto
comprueba es que el `y` que ya tienes sirve para toda la familia, y esa
comprobación es aritmética: sustituye `p = p₀ + u`, expande, lee los signos.

`sense="min"` con filas `≥` es la forma **recubrimiento**, que acota por abajo
desde un empaquetamiento factible. Dos cosas cambian y ambas son forzadas: el
dual de un recubrimiento es él mismo un empaquetamiento, así que una entrada
del dual puede ser un polinomio; y un umbral en la función de valor *es* la
factibilidad del dual agotándose. Ver
[De dónde salió parametric](CASES.md#de-dónde-salió-parametric).

**Filas de igualdad, variables libres, una afirmación, un primal.** Una fila
`"=="` tiene un dual de cualquier signo, así que no se pide su `y ≥ 0`; una
variable en `free=[...]` debe tener su columna exactamente equilibrada — el
residuo idénticamente cero. `claim=T` prueba además la cota frente a un
objetivo (`cota ≤ T` con un dual en una maximización), y cuando el test de
desplazamiento no lo muestra la cota sigue certificada y el veredicto es
`inconclusive`. `primal={var: x(p)}` en lugar de `dual` prueba la otra
dirección: toda fila se cumple y toda `x ≥ 0` no libre, así que una
minimización es como mucho `c·x(p)` y una maximización al menos; ahí se admite
cualquier sentido de fila.

**En una caja, con el dual encontrado.** `box={p: (lo, hi)}` afirma la cota en
una caja y decide cada no negatividad por **coeficientes de Bernstein** ahí,
de forma exacta — sin reparametrizar un intervalo acotado en un rayo.
`subdivide=d` parte la caja en mitades hasta `d` veces donde un solo juego de
coeficientes no basta; el certificado registra las particiones y `verify`
recalcula cada hoja. `dual="bernstein"` con `dual_degree=k` hace que certo
**encuentre** un dual polinómico: sus coeficientes de Bernstein son las
incógnitas de un único LP exacto cuyas restricciones son los coeficientes de
los residuos. Ver `examples/parametric_box.py`.

**Cuando falla un chequeo en caja, dice dónde.** Un "no demostrado" nombra la
columna, su coeficiente de Bernstein más negativo, y lo que significa. En un
**vértice** el coeficiente es el valor del polinomio ahí, así que es negativo
en ese punto y ninguna subdivisión mostrará lo contrario: esa caja necesita
otro dual, una caja más chica o una región. **En el interior**, nombra la
coordenada y el punto donde partir. En un rayo nombra el monomio desplazado
más negativo. El mismo registro está en `meta["diagnosis"]`, para un driver
que decida dónde cortar.

**Una caja cortada por una región.** Con `region=[(nombre, g), ...]` además,
un residuo solo tiene que ser no negativo donde toda `g ≥ 0`. certo lo
escribe como `Σ λ·g + s`, donde los `λ ≥ 0` son constantes sobre las
condiciones y sus productos de a pares, y `s` tiene coeficientes de Bernstein
no negativos en la caja. Los `λ` se encuentran con un LP exacto y quedan en
la hoja, y `verify` los resta y lee los signos. Con `dual="bernstein"` esos
mismos `λ` entran al LP del dual, así que certo encuentra un dual que se apoya
en la región. Los multiplicadores son constantes, no polinomios, y una hoja
con región no se subdivide. La región sigue siendo alcance, no algo
demostrado, y cada verificación la repite.

**Un dual por caja.** Con `dual="bernstein"` y `subdivide=d`, certo busca un
dual en la caja y, donde no lo hay —o no alcanza el `claim`—, la parte en
mitades y busca uno en cada mitad, hasta `d` niveles. El certificado lleva el
árbol de particiones y una pieza por hoja; `verify` recalcula que las hojas
teselan la caja y verifica cada pieza en su propia hoja. Con `claim=T` el
enunciado del conjunto es `opt ≤ T` en la caja; donde ninguna hoja lo alcanza,
se nombran las cajas que fallan y no se certifica nada.

**Factible en toda la caja: una familia de bases** *(0.39)*. `pieces=[...]`
en lugar de un dual o un primal: cada pieza un dict con `"basis"` (variables,
y filas cuya holgura es básica) o `"primal"` (fórmulas, funciones racionales
permitidas), y opcionalmente `"box"` (por defecto toda la caja) y `"region"`
(sus condiciones de frontera). Desde una base certo resuelve las filas
ajustadas exactamente -- regla de Cramer con la eliminación sin fracciones de
Bareiss, un denominador común -- y comprueba, pieza por pieza:
`A(t) N(t) = D(t) d(t)` en las filas ajustadas como identidad polinómica, `D`
de un signo en la caja de la pieza, y `N >= 0` y toda holgura `>= 0` en la
región de la pieza (Bernstein, con los multiplicadores de la región). La base
es a su vez una afirmación: una columna fuera de ella es cero, una fila fuera
de ella está ajustada. Las piezas deben CUBRIR la caja: sus cajas la teselan,
y las piezas que comparten caja se distinguen por fronteras -- `g >= 0` en
unas y `-g >= 0` en las otras -- así la cobertura es un árbol de cortes de
caja y de frontera que `verify` recorre, y nada de una frontera hay que
resolverlo. `claim=T` agrega el objetivo en el testigo de cada pieza contra
`T`. Certificado `parametric_family`, sin solver; `verify --obligation SPEC`
compara el programa fila por fila. `examples/parametric_family.py`.

### `certo atlas`

**Pregunta** — Cada caja está certificada. ¿Vale la cota en todo el dominio
que las cajas deberían cubrir?
**Spec** — `AtlasSpec`
**Responde** — un enunciado, `opt ≤ T` (o `≥`) en el dominio, o las piezas que
fallan y las celdas del dominio que ninguna pieza cubre
**Certificado** — `parametric_atlas`, **sin solver**: cada pieza verificada de
nuevo y el cubrimiento recalculado
**No establece** — nada en una celda cubierta solo por una caja `cited`, de la
que el enunciado pasa a depender. Una región es alcance, igual que en
`parametric`.

    AtlasSpec(domain={"p": (0, 1), "q": (0, 1)},
              region=[("cut", p - q - Fraction(1, 4))],
              claim=1,
              pieces=["out/box1.json", "out/box2.json", "out/box3.json"])

Una cota demostrada caja por caja deja una frase suelta, "así que vale en todo
el dominio", y ahí es donde se esconde una franja que falta. `atlas` comprueba
cuatro cosas:
1. cada pieza verifica;
2. todas las piezas son del **mismo programa** (objetivo, restricciones,
   sentido, variables libres) y demuestran el **mismo claim** en el mismo
   sentido;
3. ninguna pieza supone una condición de región que el dominio no tenga;
4. las piezas **cubren** el dominio.

El cubrimiento es exacto. El dominio se parte en los bordes de las piezas
hasta que cada celda esté dentro de una pieza, o fuera de la región, lo que se
muestra con una condición cuyos coeficientes de Bernstein son todos negativos
en esa celda. Una celda que no es ninguna de las dos cosas se **nombra**, con
sus coordenadas. Las cajas son cerradas, así que cubierto significa cubierto
punto por punto. Una celda que solo toca el borde de la región no se excluye:
necesita una pieza.

Las piezas dadas como rutas se **referencian** por ruta y digest, así que un
atlas de dos mil cajas no las lleva todas. `verify` encuentra cada pieza donde
se registró, o por nombre en el directorio de trabajo, y rechaza una cuyo
digest cambió. Las piezas dadas como `ParametricSpec` se corren y se
incrustan. Un certificado del test de desplazamiento sobre un rayo `p ≥ p0`
cubre todo lo que está sobre sus pisos. `cited=[(caja, "fuente")]` cubre cajas
con un resultado externo: el enunciado pasa a ser **relativo** a él, y cada
verificación lo lista.

**Un programa, un claim.** Cada pieza debe estar certificada para el mismo
programa -- objetivo, restricciones, sentido, variables libres -- y un rechazo
nombra las piezas que difieren y en qué. El claim es `claim=("<=", T)`, o
`claim=T` con el sentido en que las piezas acotan el óptimo; una pieza
certificada con su PROPIA cota `B` -- o sin claim -- cuenta donde `T - B >= 0`
en su caja, lo que se comprueba con coeficientes de Bernstein y `verify`
recalcula desde la cota de la propia pieza. Así las piezas pueden probar una
cota más fina que la que el enunciado necesita, y no hay que recertificarlas
con ella.

Todavía no: **cartas**. Un dominio cubierto en varios sistemas de coordenadas
necesita que el cambio de coordenadas sea parte de lo que se comprueba, y eso
no está aquí.

### `certo nonneg`

**Pregunta** — ¿Este polinomio es >= 0 en una caja -- o en la parte que corta
una región?
**Spec** — `NonnegSpec`
**Responde** — DEMOSTRADO con el certificado de Bernstein, o REFUTADO con un
punto de la caja, dentro de la región, y el valor negativo exacto ahí
**Certificado** — `polynomial_nonneg`, **sin solver**: coeficientes de
Bernstein recalculados en cada hoja, o el punto evaluado
**No establece** — nada cuando es INCONCLUSO: los coeficientes siguieron
negativos tras `subdivide` bisecciones y ningún punto de la grilla fue
negativo. Puede que igual valga; el detalle dice dónde cortar.

    NonnegSpec(poly=Fraction(3, 10) - x, box={"x": (0, Fraction(1, 2))},
               region=[("below_root", Fraction(3, 40) - x**2)])

"P >= 0 en una caja" había que disfrazarlo de LP con dual cero. La región es
también la forma de escribir exacto un extremo ALGEBRAICO: `[0, sqrt(3/40)]`
es la caja `[0, 1/2]` con `3/40 - x^2 >= 0`, en vez de un corte racional
cercano y dos cotas justificadas a mano. La maquinaria es la que ya usan
`parametric` y `atlas`; esto es ella como comando. Un cero que TOCA dentro de
la caja -- `x^2` en `[-1, 0.99]` -- deja un coeficiente negativo en cada celda
a su alrededor, así que la caja se corta en las raíces racionales del
polinomio y de su derivada, y el punto de corte se registra y se recomprueba.

Un extremo abierto, `box={"x": (0, None)}`, es un rayo, y ningún árbol de
Bernstein lo cubre. Ahí el test es el desplazamiento `v -> lo + u`: todo
coeficiente >= 0 tras restar múltiplos no negativos de las condiciones de la
región y de los techos que la caja sí tiene (`hi - v >= 0`), rederivado por
`verify` con aritmética. Es suficiente, no necesario -- `(x-1)^2 + 1` en
`[0, +inf)` conserva un coeficiente negativo -- así que lo que no alcanza es
INCONCLUSO, y lo dice; desde `x >= 1` el mismo polinomio queda demostrado.
`(None, hi)` se rechaza: sustituye `v -> -v`.

Rayos y lados acotados se mezclan en una misma caja, y se usan los techos:

    R = Poly.var(("R", "x"), "R"); x = Poly.var(("R", "x"), "x")
    NonnegSpec(poly=R * (1 - x + x*x), box={"R": (0, None), "x": (0, 1)})

`meta["method"]` dice qué test corrió -- `bernstein` o `shift` -- para un
cliente que no debería sacarlo del texto del detalle.

**Un polinomio escrito con `/`.** `NonnegSpec(clear_denominators=True)` lee
`poly` como `N / D`, prueba el SIGNO de `D` en toda la caja (Bernstein,
estricto) y certifica `N` -- o `-N` cuando `D` es negativo ahí. La orientación,
el denominador y su prueba viajan en el certificado (`cleared`), y `verify`
rehace ambos; un `D` que se anula o cambia de signo en la caja se rechaza.

*(0.35)* Los productos de la región se nombran igual sea cual sea el orden
en que se declararon las condiciones (0.34 rechazaba certificados válidos con
los nombres desordenados; uno escrito entonces se sigue leyendo), y el nombre
de una condición no puede contener `*`. La corrida respeta `--timeout` dentro
del tensor de Bernstein y del simplex de los multiplicadores -- 0.34 seguía
minutos después. Una CONSTANTE no necesita caja: su signo se lee.

**Un testigo hallado afuera, comprobado aquí** *(0.39)*. Varias sesiones
hallaban sus multiplicadores con un LP externo y reconstruían el certificado a
mano.

* `multipliers={"g": "1/2", "g*h": 3, "g*h*k": 1}` -- constantes sobre las
  condiciones y sus productos (hasta seis factores, nombrados con `*` en
  cualquier orden). certo comprueba que cada uno es un término conocido y
  `>= 0`, y certifica el resto `poly - sum(lambda * term)` por Bernstein,
  partiendo hasta `subdivide` veces. No se busca nada; lo que falla se dice --
  un término desconocido, un multiplicador negativo, o un resto con un
  coeficiente negativo (`why: negative_coefficient`). CLI `--multipliers
  JSON`, MCP `multipliers`.
* `witness=` -- un árbol o BOSQUE de Bernstein externo, o la ruta de su JSON:
  la forma que escribe `nonneg_leaves` (`{"leaves": [{"box", "degrees",
  "region", "coefficients"?}]}`), el `{"tree": ...}` propio de certo, o un
  certificado `polynomial_nonneg`. Atado primero a ESTA obligación: un
  polinomio, anillo, caja o región que declare debe ser el de la spec, o se
  rechaza nombrando qué difiere. Las hojas deben teselar la caja -- un bosque
  se vuelve el árbol de certo por cortes que ninguna hoja cruza, y un
  solapamiento, un hueco o una hoja fuera se rechazan -- y cada hoja se
  recalcula. Los coeficientes que traiga se comparan y se cuentan las
  discrepancias (`meta["coefficients_disagreeing"]`); decide la aritmética de
  certo. CLI `--witness FILE`, MCP `witness_path`.
* `products=3` -- cuando las condiciones y sus productos de a pares no
  bastan, se construyen productos de tres (hasta `products`) factores de las
  condiciones ACTIVAS -- las que no son ya `>= 0` en la caja -- y se vuelven a
  buscar los multiplicadores. `verify` construye un término producto a partir
  de las propias condiciones. `examples/nonneg_multipliers.py`.

### `certo assign`

**Pregunta** — Ítems a receptores con capacidades: ¿cuántos caben, y por qué
no más?
**Spec** — `AssignmentSpec`
**Responde** — la asignación entera más grande, y un conjunto de Hall `U` de
receptores con `cap(U) + |ítems no confinados a U|` igual a su tamaño; con un
`target` fuera de alcance, REFUTADO y `U` nombra el cuello de botella
**Certificado** — `assignment`, **sin solver**: cada asignación comprobada
contra lo permitido al ítem, cada carga contra su capacidad, y la cota de
Hall recontada desde los datos
**No establece** — que los datos sean tu problema: los ítems, los receptores
permitidos y las capacidades son la entrada de la afirmación, y no escribir
una matriz es justamente la idea -- un óptimo exacto de un LP equivocado sigue
siendo exacto.

    AssignmentSpec(items=PAGINAS, allowed={pagina: [hosts que puede usar]},
                   capacities={host: k}, target=len(PAGINAS))

Todo ítem asignado cae en `U` (a lo más `cap(U)` de ellos) o tiene permitido
algún receptor fuera (a lo más los ítems no confinados a `U`), así que
ninguna asignación supera ese número, y una que lo alcanza es máxima.
`U = {}` dice que no hay suficientes ítems; `U` = todo receptor, que no hay
suficiente capacidad; lo intermedio es un cuello de botella, y el detalle lo
nombra. `examples/assignment_hall.py`: seis páginas, caben cinco, y `{a, b}`
es la razón.

**Conflictos físicos** *(0.35)*: `resources={item: [...]}` (los spokes de
una base, sus extremos) vuelve físico el problema -- los ítems de un mismo
receptor deben usar recursos disjuntos dos a dos, un emparejamiento por host.
El flujo y su cota de Hall se mantienen (la relajación, y una cota superior
del problema físico); al lado se busca y comprueba una asignación FÍSICA.
Cuando el óptimo de la relajación repite un recurso, el resultado lo dice por
nombre -- "el óptimo de la relajación, NO un packing físico" -- y es PROVED
solo cuando la asignación física alcanza el objetivo, REFUTED cuando la cota
de Hall queda por debajo, e INCONCLUSIVE entre medio.

**Pesos** *(0.41)*: `weights={item: w}` o `{item: {receptor: w}}`, exactos,
pregunta por la MEJOR asignación y no por la más grande. `sense="max"` deja un
ítem fuera cuando eso pesa más, salvo con `complete=True`; `sense="min"` lee
los pesos como costos y asigna todos los ítems; `target` es entonces un peso
total. El certificado, `weighted_assignment`, guarda un precio por ítem y por
cupo de receptor con `ítem + receptor >= peso` en cada par permitido: ninguna
asignación pesa más que todos los precios juntos, y esta pesa justo eso.
Cuando no caben todos los ítems y todos deben entrar, la respuesta es REFUTADO
con el conjunto de Hall de la pregunta sin pesos. Los pesos y `resources` no
se combinan. `examples/assignment_weighted.py`.

### `certo closure`

**Pregunta** — Un estado queda excluido cuando hay una jugada tal que, sea
cual sea la respuesta, alguna elección lleva a un estado excluido antes.
¿Termina excluido todo objetivo?
**Spec** — `ClosureSpec`
**Responde** — las exclusiones, por rondas; o un conjunto de estados que
ninguna jugada excluye, con el objetivo dentro
**Certificado** — `state_closure`, **sin solver**: los objetivos y las
exclusiones iniciales se reconstruyen desde el modelo, cada respuesta se
vuelve a enumerar, y cada exclusión se apoya solo en rondas ANTERIORES
**No establece** — que el modelo sea tu objeto. Que un grafo responda a una
jugada con una de las respuestas listadas, y que renombrar o reordenar no
cambie nada en él, es la matemática que queda de tu lado.

Es la regla de los intercambios de Kempe, las configuraciones reducibles y las
extensiones de una precoloración: un estado es una palabra de colores en la
frontera, una jugada son dos colores, una respuesta empareja los extremos que
unen los caminos de esos dos colores, y una elección es un conjunto no vacío
de esos caminos para intercambiar.

    ClosureSpec(positions=6, colours=3, responses="noncrossing",
                targets="all",
                initial={"extends": {"vertices": VERTICES}, "among": "states"})

| Campo | Qué dice |
|---|---|
| `positions`, `colours` | un estado es una palabra de ese largo en esos colores |
| `responses` | con qué emparejamientos puede responder la parte oculta: `"signed"` (extremos de igual color con `signs` opuestos, de distinto color con el mismo), `"noncrossing"` (posiciones en orden cíclico), `"any"` |
| `signs`, `blocks` | un lado por posición; listas de posiciones cuyo orden no importa |
| `renaming` | los nombres de los colores no importan (por defecto) |
| `targets` | palabras, dígitos fijos y minúsculas libres (`"0120aa"`), o `"all"` |
| `initial` | `{"distinct": [posiciones]}`, `{"words": [...]}` o `{"extends": {"vertices": [...]}}` -- la coloración se extiende a esa pieza, cada vértice una lista de aristas, una posición o un nombre. `"among": "states"` lo pide a todo estado, no solo a los objetivos |
| `rounds` | exclusiones halladas en otra parte, `[["palabra:ab", ...], ...]` |

Un objetivo es un estado solo si todo par de colores tiene alguna respuesta;
si no la tiene es un error del modelo, y se informa: nunca es una exclusión
por falta de respuesta.

`examples/closure_birkhoff.py` es el diamante de Birkhoff: 31 coloraciones de
la frontera, 16 que se extienden, 15 exclusiones en cinco rondas.
`examples/closure_kempe_gap.py` NO cierra: cinco estados responden a toda
jugada sin salir de los cinco. Eso refuta la regla en este modelo. No dice que
algún objeto tenga esos estados.

* `--rounds FILE` -- repite exclusiones halladas en otra parte (un certificado
  de certo o un JSON con `rounds`; en MCP, `rounds_path`). Si las rondas
  comprueban y no llegan a todos los objetivos es INCONCLUSO, con los que
  quedan; la que no comprueba se nombra con la respuesta en que falla.
* `--no-prune` conserva toda exclusión hallada; por defecto quedan solo las
  que los objetivos necesitan. No se afirma que sean las mínimas.
* `--max-states N` -- la búsqueda se detiene ahí y lo dice (200.000 por
  defecto).

**Un sistema en código.** Si el modelo no cabe en esos campos, da
`moves(estado)`, `respond(estado, jugada)`, `outcomes(estado, jugada,
respuesta)` y, si hace falta, `canon(estado)`. El certificado guarda la TABLA
que escribieron esas funciones. El juego sobre la tabla se comprueba entero;
que la tabla liste toda respuesta se supone, así que `verify` responde con
grado `relative` y nombra el supuesto.

**En Lean.** `certo export closure.json --lean` escribe un archivo que no
importa nada: un verificador de estos juegos, el teorema de que una repetición
que evalúa a `true` demuestra la conclusión, los datos, y `decide +kernel`. Te
deja una sola hipótesis, `Realizable`: los estados que muestran tus objetos
son cerrados bajo las simetrías y responden a cada jugada con uno de los
emparejamientos. Los emparejamientos se enumeran dentro de Lean, nunca se
toman del certificado.

### `certo pin`

**Pregunta** — Un cubrimiento da `cp(G) <= X` y un LP da `cp(G) >= X`: ¿pueden
ser UN certificado de que `cp(G) = X`?
**Spec** — `PinSpec`
**Responde** — `cp_r(G) = X` DEMOSTRADO cuando las cotas se encuentran; el
rango certificado `ceil(L) <= cp_r(G) <= X` cuando no
**Certificado** — `pinned_value`, **sin solver**: ambas mitades re-verificadas,
atadas a una lista de aristas, y sus números comparados
**No establece** — para una mitad inferior de un LP tuyo (`opt --round`), que
el LP acote `cp(G)` por abajo: `assumption=` lo declara, y el resultado es
RELATIVO a eso.

    PinSpec(edges=EDGES, max_size=3,
            upper=CoverSpec(universe=EDGES, parts=FANO, cliques=True, max_size=3),
            lower=CliqueLPSpec(edges=EDGES, problem="partition",
                               weight={"constant": 1}, max_size=3))

El amarre es el punto, y es la lección de la auditoría de 0.20.0: dos
certificados verificados cada uno por su cuenta no dicen nada el uno del
otro. Aquí el cubrimiento debe ser por cliques de orden <= r de exactamente
las aristas del payload, y el LP debe contar cliques, cubrir cada arista una
vez y admitir toda pieza de orden <= r -- un LP sobre menos piezas tiene un
óptimo MAYOR y no acota nada. `examples/pin_fano.py`: el plano de Fano da
`cp_3(K_7) = 7`.

### `certo peak`

**Pregunta** — Lo resolví para `n = 1..40`. ¿Qué entero es el mejor para TODO
`n`?
**Spec** — `PeakSpec`
**Responde** — el maximizador entero y el valor ahí, para toda la familia
**Certificado** — `integer_peak`, **sin solver**: expandir y leer signos
**No establece** — nada para un maximizador con coeficientes no enteros, que se
**rechaza** en vez de suponerse entero. Un argumento sobre un punto que no
existe no demuestra nada.

Un texto llega a la respuesta así: completa el cuadrado, observa que el
objetivo es entero en argumento entero, concluye que el máximo es el **suelo**
del pico continuo. Cada paso es correcto y ninguno es comprobable, porque el
suelo de una expresión paramétrica no es un polinomio: no hay nada que
expandir.

Mueve en cambio el origen al maximizador afirmado `x*`. Para cualquier paso
entero `t`, `q(x* + t) − q(x*) = A t² + q'(x*) t`, que para `A < 0` es `≤ 0`
para todo entero `t` no nulo **exactamente cuando** `A ≤ q'(x*) ≤ −A`. Dos
desigualdades polinomiales, comprobadas con el mismo desplazamiento que usa
`parametric`. Ningún suelo en ninguna parte.

`x*` es entero, así que el valor **se alcanza**: el certificado dice que ningún
entero lo supera *y* que este entero llega ahí.

### `certo entry`

**Pregunta** — ¿Dónde cruza esto la línea por primera vez — y por cuán poco?
**Spec** — `EntrySpec`
**Responde** — el índice del primer cruce, el valor ahí, y los dos términos que
lo acotan
**Certificado** — `first_entry`, **sin solver**: racionales exactos
**No establece** — que la sucesión sea la que querías. El prefijo lleva los
valores hasta el cruce y nada más allá, porque nada más allá es parte de la
afirmación.

```
$ certo entry examples/first_entry.py
DEMOSTRADO  [unsat]
  cruza 1/2 por primera vez en el índice 9, donde el valor es 3/5 -- y por
  como mucho la cota de paso, así que dentro de [1/2, 7/10)
```

### `certo moment`

**Pregunta** — ¿El número esperado de eventos malos es menor que uno — así que
existe un objeto bueno?
**Spec** — `MomentSpec`
**Responde** — la esperanza, y la masa que deja
**Certificado** — `first_moment`, **sin solver**: volver a sumar racionales
exactos y comparar
**No establece** — que las probabilidades describan el experimento que querías.
Lo que se comprueba es que *son* probabilidades, que la suma es la suma, y que
la comparación se cumple.

```
$ certo moment examples/first_moment.py
DEMOSTRADO  [unsat]
  E[X] = 15/32 < 1, así que ALGÚN RESULTADO NO TIENE NINGUNO: existe un objeto
  que evita los 15 eventos
```

### `certo ratio`

**Pregunta** — ¿Es cierta esta desigualdad de fracciones para TODO `n`, sin
solver?
**Spec** — `RatioSpec`
**Responde** — el numerador despejado y el signo del denominador
**Certificado** — `ratio_bound`, **sin solver**: multiplicar en cruz, expandir,
leer signos
**No establece** — nada por debajo del suelo. Vale para todo valor del
parámetro en el suelo o por encima y no dice nada por debajo.

```
$ certo ratio examples/ratio_window.py
DEMOSTRADO  [unsat]
  para todo n >= 2: (n - 2) / (n^2) <= (1) / (n)
  diferencia: 2*n
```

### `certo family`

**Pregunta** — ¿Cuál es el mayor de estos diez mil LP — y puede algo superarlo?
**Spec** — `FamilySpec`
**Responde** — el ganador, su valor, y un dual que certifica que nada más lo
alcanza
**Certificado** — `family_extremum`; la verificación reconstruye el programa de
cada ítem desde el spec
**No establece** — que la familia sea la que querías. La completitud de `items`
la afirma el spec, igual que el dominio de un barrido.

### `certo exists`

**Pregunta** — ¿Existe alguno — y si no, puedes demostrarlo?
**Spec** — `CoverSpec`
**Responde** — un modelo, o una refutación DRAT
**Certificado** — `cnf_model` o `drat`, ambos **sin solver**
**No establece** — nada fuera del conjunto de candidatos que diste.

```
$ certo exists examples/no_decomposition.py
DEMOSTRADO  [unsat]
  NO existe recubrimiento exacto sobre estas 9 partes candidatas, para un
  universo de 15. La refutación DRAT lo dice; no necesita solver para
  re-comprobarse
```

---

**Todo clique como candidato.** "No hay partición en a lo más k cliques" es tan
fuerte como el conjunto de candidatos; `certo.existence.cliques_of(n, edges)`
construye todos los cliques del grafo -- aristas, triángulos, K4,
`min_size`/`max_size` para acotarlos -- así la refutación es sobre el grafo y no
sobre una lista (`examples/clique_partition.py`: el octaedro necesita cuatro
cliques). `triangles_of` es el caso de tamaño tres.

## ¿Vale para todos los casos?

### `certo sweep`

**Pregunta** — ¿Vale para todo grafo de `n` vértices?
**Spec** — `SweepSpec` para grafos, `DomainSpec` para cualquier dominio finito
**Responde** — el veredicto sobre la familia, **y cuál de tres niveles se
estableció sobre el predicado**
**Certificado** — `sweep` / `domain_sweep`; la libertad de solver depende del
predicado
**No establece** — el teorema. Se comprobó un dominio finito, no todo `n`. Y,
por separado: nada dice que el predicado respondiera bien, salvo que devolviera
certificados.

Esas dos salvedades son independientes, y el banner nombra qué nivel obtuviste:

| Nivel | Qué se sostiene | Cuándo |
|---|---|---|
| **certificado** | cada evaluación lleva su propio certificado; no se confía nada en el predicado | el predicado devuelve `Outcome(ok, cert=...)` **y** `--cert-all` los guarda |
| **reproducible** | el dominio, su hash, y un vector de veredictos: repetir el predicado da las mismas respuestas | un predicado `bool` pelado — el caso común |
| **registrado** | solo el dominio y su hash | el spec no está, se movió, o nunca se selló |

Un banner verde sobre once mil booleanos sin comprobar es donde la formulación
antigua hacía más daño: no hay contraejemplo al que ir a mirar.

**Certificado en una línea, para una partición en cliques.** Un predicado
cuyo SÍ es "estos conjuntos de vértices dividen las aristas en a lo más `k`
cliques" devuelve

    return Outcome.clique_partition(g, parts, at_most=k)

y `cover` lo comprueba. El certificado viaja con el ítem, y `verify` comprueba
que cada cover guardado sea un cover de las aristas de **su propio** grafo,
así que una partición archivada bajo el grafo equivocado falla. Una partición
que no funciona (una parte que no es clique, una arista que falta, demasiadas
partes) deja ese ítem **no concluyente**, no como contraejemplo: otra
partición podría funcionar, y una partición no refuta nada. Con `--cert-all`
cada SÍ conserva su certificado, y el sweep llega al nivel **certificado**.

`--witnesses` descompone los contraejemplos en órbitas bajo una simetría que
declares. `--collect` mide en vez de refutar, en racionales exactos.
`--n-range 3..8 --stop-on-first` da un subcertificado por tamaño más la
afirmación de que nada falló por debajo del primer fallo, y nombra los tamaños
donde la familia está **vacía** — donde el enunciado solo se cumple por
vacuidad; `verify` recalcula esa lista. `lint` mira además n = 0, 1, 2 por
debajo del tamaño barrido. Tratamiento completo
en [Qué establece un barrido](CASES.md#qué-establece-un-barrido).

### `certo cases`

**Pregunta** — ¿Para cada ítem de un dominio finito / es este CNF insatisfacible?
**Spec** — `CNFSpec`, o `DomainSpec`
**Responde** — satisfacibilidad, con una **prueba DRAT** cuando es
insatisfacible
**Certificado** — `drat`, **sin solver**: comprobación RUP/RAT
**No establece** — el teorema. Resuelve el **caso finito**.

El CDCL incorporado es Python y es lento. Existe porque el registro de pruebas
de pysat no funciona en Windows, y sin prueba no hay certificado. Para
instancias grandes: `certo cases spec.py --solver-binary /ruta/a/cadical`.

No hace falta que confíes en ese CDCL. Una prueba malformada la rechaza el
verificador DRUP y obtienes `ERROR`, no `DEMOSTRADO`. **El verificador audita
al solver.**

### `certo shrink`

**Pregunta** — Mi contraejemplo es enorme. ¿Cuál es el de verdad?
**Spec** — `SweepSpec` o `DomainSpec`, con un `reduce`
**Responde** — un testigo minimal, con el descenso registrado
**Certificado** — `shrink_graph` / `mus`; necesita el módulo del spec
**No establece** — que sea mínimo. Da un contraejemplo **1-minimal**, no
mínimo.

Tiene que saber qué significa "un paso más pequeño". Las formas que se repiten
tienen nombre:

| `reduce=` | Hace |
|---|---|
| `"auto"` | elige según el tipo del ítem, o **se niega** |
| `"sets"` | quita un elemento |
| `"sequences"` | quita un elemento de una lista o tupla |
| `"decrement"` | baja una coordenada entera en uno |
| `"graphs"` | borra un vértice |
| `"masks"` | apaga un bit |
| un invocable | lo que escribieras — intacto |

`auto` trata una tupla de enteros como **punto de parámetros**, no como
colección: `(3, 1)` se reduce a `(2, 1)` y `(3, 0)`, no a `(1,)` y `(3,)`. Y se
niega ante un tipo que no reconoce en vez de inventar algo —un testigo minimal
para la relación equivocada se ve exactamente igual que uno minimal para la
correcta.

La traza registra el **índice** tomado en `reduce()` en cada paso, no solo el id
resultante, que es lo que permite a la verificación repetir el descenso exacto
en vez de rehacer la búsqueda.

### `certo sweep --witnesses`

**Pregunta** — Mil fallos. ¿Cuántos objetos son?
**Spec** — `SweepSpec` o `DomainSpec` con `canonicalize=` o `labelling=`
**Responde** — las órbitas de los contraejemplos, y un testigo minimal por
órbita
**Certificado** — `sweep` llevando la descomposición en órbitas
**No establece** — que dos ítems con la misma forma canónica estén realmente en
la misma órbita, cuando pasas `canonicalize`. Eso lo afirma el spec. Pasar
`labelling` lo mueve al lado comprobado.

Un barrido que reporta 1400 contraejemplos donde hay cuatro estructurales no te
ha dicho cuatro cosas y las ha enterrado: te ha dicho una cosa 1400 veces y ha
dejado la lectura a tu cargo.

```
$ certo sweep examples/sweep_orbits.py
REFUTADO  [sat]
  REFUTADO: 10 contraejemplos de 64 examinados -- 10 etiquetados, 3 salvo simetría
  órbitas (de los contraejemplos):
    (1,2,3)   x6   (1,2,3), (1,3,2), (2,1,3)
    (1,1,4)   x3   (1,1,4), (1,4,1), (4,1,1)
    (2,2,2)   x1   (2,2,2)
```

Nada aquí sabe cuál es el grupo, y no le hace falta: le hace falta saber cuándo
dos ítems son iguales. El representante es el de id más pequeño: una regla
arbitraria, pero **determinista**, así que dos ejecuciones nunca producen
certificados que parezcan contradecirse diciendo lo mismo.

La línea de honestidad, y la alternativa que la mueve, en
[Órbitas que puedes comprobar](CASES.md#órbitas-que-puedes-comprobar).

### `certo enum`

**Pregunta** — ¿Qué grafos de `n` vértices hay, salvo isomorfismo?
**Spec** — `SweepSpec`, o flags
**Responde** — la lista canónica y su hash
**Certificado** — `graph_set`, **sin solver**
**No establece** — la **completitud**. El certificado verifica la no isomorfía
y los filtros, no que la familia sean todos.

`filters` acepta invocables junto a los nombrados. Los conteos se mantienen
separados (`enumerated` antes de filtrar, `in_family` después), y `verify` dice
claramente que un filtro programable no puede re-comprobarse solo desde el
certificado, porque vive en el spec.

---

## Álgebra, números y estructuras

### `certo ideal`

**Pregunta** — ¿Tienen solución estas ecuaciones polinomiales?
**Spec** — `IdealSpec`
**Responde** — los cofactores de Gröbner que muestran `1 ∈ I`, o que certifican
`f = Σ hᵢgᵢ`
**Certificado** — `ideal`, **sin solver**: expandir un producto y comparar
coeficientes
**No establece** — nada sobre raíces **reales**. El cuerpo es ℂ. `1 ∈ I` refuta
soluciones sobre ℂ, y por tanto sobre ℝ, ℚ y ℤ; el recíproco no vale.

```
$ certo ideal examples/ideal_inconsistent.py
DEMOSTRADO  [unsat]
  el sistema NO tiene solución común: 1 está en el ideal, y los cofactores lo
  demuestran
  cofactores:
    g0 * (2/7)
    g1 * (2/7*y - 3/7)
    g2 * (-2/7*x - 3/7)
```

Multiplica eso y sale `1`. Esa es toda la demostración. Encontrar los
cofactores es un cálculo de base de Gröbner; una biblioteca que solo dice "sí,
está en el ideal" te deja con su palabra y nada más.

**Decide.** La pertenencia a una base de Gröbner es decidible, así que una
respuesta negativa es `REFUTADO`, no `unknown_solver`. Eso es raro en esta
herramienta y vale la pena usarlo: `prove` sobre un sistema de igualdades
polinomiales puede atascarse donde esto responde.

**Los cofactores que ya tienes** van en el spec, `IdealSpec(cofactors=[...])`,
uno por ecuación (0 donde no se usa): certo expande la combinación -- la
comprobación que hace `verify` -- y no busca nada; un cofactor equivocado
vuelve con su residuo (`examples/ideal_supplied.py`). **`--eliminate-linear`**
(o `eliminate_linear=True`) sustituye primero cada definición con pivote
RACIONAL no nulo, resuelve el sistema menor y devuelve los cofactores a las
ecuaciones ORIGINALES; cada sustitución se registra y `verify` la reproduce,
rechazando una editada. **`nonzero=[...]`** declara los denominadores
limpiados para llegar a los polinomios: la identidad vale donde no se anulan,
el grado es `relative`, y `status` los lista como deuda. **`--progress`**
imprime, a lo más una vez por segundo, los pares hechos y pendientes, el
tamaño de la base y el mayor número de términos -- nunca una expresión.

**Denominadores, eliminados y registrados.** `--clear-denominators` (o
`IdealSpec(clear_denominators=True)`) lee una ecuación o afirmación escrita
con `/` como fracción `N / D` y certifica `N`: exacto donde `D` no se anula,
que es justo lo que dice el certificado. Cada `D` no constante se agrega a
`nonzero` y queda en `cleared` con la ecuación de la que salió; `verify`
rechaza un denominador eliminado que falte en los supuestos, y el grado es
`relative`. No se cancela nada, así que ningún factor se divide sin verse.
Sin la opción, una división por una variable se rechaza y el mensaje dice
cómo pedir esto.

### `certo eliminate`

**Pregunta** — Quita `t` y dime la condición sobre `s`
**Spec** — `EliminateSpec`
**Responde** — la resultante, con la identidad de Bézout `Res = A·f + B·g`
adjunta
**Certificado** — `resultant`, **sin solver**: expandir dos productos y restar
**No establece** — suficiencia sobre ℝ. `Res = 0` es **necesario** para una
raíz común sobre cualquier cuerpo, **suficiente** sobre uno algebraicamente
cerrado, y solo donde los coeficientes principales no se anulan ambos. `verify`
nombra ese lugar específicamente.

```
$ certo eliminate examples/eliminate_parameter.py
SATISFACIBLE  [sat]
  eliminada t. Solo existe raíz común donde esto se anula: -4*s^3 + 1
```

Ese ejemplo está elegido para que lo compruebes a mano: sustituye `t² = s` en
`t³ + st + 1` para obtener `2st + 1`, de donde `t = −1/(2s)`, y de vuelta en
`t² = s` sale `4s³ = 1`.

Calcular una resultante es un determinante sobre un anillo de polinomios;
comprobar una es expandir dos productos. El determinante es Bareiss —libre de
fracciones, donde cada división es una división polinomial cuyo resto se
**afirma cero** en vez de suponerse.

Una resultante constante no nula es una refutación, concluyente en la dirección
fuerte y al coste de un determinante.

**Dos definiciones de la misma cantidad son esta pregunta.** Un primer momento
que fija `A m = P6 t^4` y un segundo que fija `A^2 m = P11 t^6` son dos
ecuaciones para una `A`, y si concuerdan es la resultante del par en `A`:

```
$ certo eliminate examples/overdetermined.py
  eliminada A. Solo existe raíz común donde esto se anula:
  m*P6^2*t^8 - m^2*P11*t^6
```

que factoriza como `m t^6 (P6^2 t^2 - m P11)`, así que fuera de los casos
degenerados la condición de compatibilidad es `P6^2 / P11 = m / t^2` --la
identidad que produce un argumento de doblado, recuperada en vez de supuesta.
Una incompatibilidad hallada así se halla ahora, no cuando la formalización se
niega a cerrar.

**Exactamente dos polinomios**, porque eso es una resultante. Iterarla por
pares sobre un sistema mayor introduce factores extraños que nada aquí podría
certificar como espurios; tres definiciones de una cantidad es una pregunta de
pertenencia a un ideal, y `ideal` es el comando para eso.

### `certo sos`

**Pregunta** — ¿Es este polinomio no negativo en todas partes?
**Spec** — `SOSSpec`
**Responde** — cuadrados racionales exactos
**Certificado** — `sos`, **sin solver**: expandir un producto
**No establece** — negatividad, nunca. Desde grado 4 en 3 variables hay
polinomios no negativos que no son sumas de cuadrados —el de Motzkin es el
estándar— y `certo sos` vuelve con `unknown_solver` sobre él, nunca con "el
polinomio se va a negativo".

El proceso: escribe `p = zᵀGz` (una condición lineal sobre `G`), encuentra una
`G` numérica por proyecciones alternadas sobre ese subespacio y el cono PSD,
redondéala, **proyecta de vuelta al subespacio exactamente en `Fraction`**, y
haz un LDLᵀ exacto. Si cada pivote es no negativo, la descomposición *es* la
suma de cuadrados. Los flotantes fueron la búsqueda; nunca llegan al
certificado.

Para grado 2, `farkas --nonlinear` es más barato y llega antes.


**La búsqueda numérica es Clarabel cuando está instalado**, un SDP de punto
interior que maximiza el menor autovalor de `G`; sin él, proyecciones
alternadas sobre el subespacio y el cono PSD. La diferencia es dónde cae el
punto. Las proyecciones paran en la *frontera* del cono, con autovalores
recortados a cero exacto, y redondear un punto de frontera rompe la
semidefinitud. Un punto interior deja margen. Sobre treinta sumas de cuadrados
aleatorias, de dos a cuatro variables y grado cuatro a seis, las proyecciones
certificaron **6** y Clarabel **26**, casi siempre con denominador 1. Se prueban
las dos, la mejor primero, así que instalar Clarabel solo puede añadir
certificados. Clarabel viene en `certo[numerics]`.

No ayuda a un polinomio que solo es suma de cuadrados a través de matrices de
Gram *singulares*: no hay interior que encontrar. Ese es el caso de **toda
desigualdad con caso de igualdad**, y pesa menos de lo que parece — las siete
ajustadas que se midieron (AM-GM en dos, tres y cuatro variables, Lagrange, una
séxtica) se certifican todas, porque sus matrices de Gram son racionales con
entradas pequeñas. Lo que sigue fallando es una suma de *pocos* cuadrados con
coeficientes *genéricos*. La reducción facial se probó y se midió, y **no** es
la cura: la cara mínima la generan ceros comunes algebraicos y no es racional.
El certificado racional vive en una sub-cara de rango menor; encontrarlo sigue
abierto.
### `certo number`

**Pregunta** — ¿Es primo este entero?
**Spec** — `NumberSpec`, o `--n`
**Responde** — un certificado de Pratt, o una factorización con
`--question factor`
**Certificado** — `number`, **sin solver**: exponenciación modular
**No establece** — nada más allá de la primalidad de lo que preguntaste.

`n.is_prime()` es cierto, rápido y no citable. Un certificado de Pratt es el
mismo hecho con la evidencia adjunta: `n` es primo exactamente cuando algún `a`
genera `(ℤ/n)*`, y esos factores primos de `n−1` también necesitan
certificados, así que la cosa es un **árbol** que recurre hasta 2.

Tres detalles que separan un certificado de un test:

* **La lista de factores debe estar completa.** Omitir un factor primo de `n−1`
  dejaría pasar un compuesto, así que `verify` comprueba que los factores
  multiplican de vuelta a `n−1` antes de mirar el testigo.
* **Números de Carmichael.** 561 pasa la condición de Fermat para la mayoría de
  bases; la condición de orden lo atrapa, y `certo number --n 561` vuelve
  `REFUTADO` sin certificado.
* **El testigo es reproducible.** Las bases pequeñas se prueban en orden y no
  al azar, así que el mismo `n` da el mismo certificado —y el mismo digest— en
  cualquier máquina.

### `certo cover`

**Pregunta** — ¿Es esto realmente una partición en cliques, y de qué tamaño?
**Spec** — `CoverSpec`
**Responde** — cada parte comprobada como clique, cada elemento contado
exactamente una vez, y con `--optimize --prove-optimal`, a qué distancia queda
del mínimo
**Certificado** — `exact_cover`, **sin solver**: conteo
**No establece** — minimalidad, salvo que la pidas. Un certificado de
recubrimiento es una cota **superior**.

Esa última línea le costó trabajo real a alguien: un usuario leyó uno como si
fuera un óptimo, reportó una construcción de 780 partes donde la obvia usa unas
41, y llamó a la diferencia una propiedad del grafo en vez de un hecho sobre su
construcción. Nada en el certificado estaba mal; la mitad que faltaba era la
cota inferior.

```
$ certo cover examples/cover_optimize.py --optimize --prove-optimal
  y a qué distancia queda del mínimo:
    tu recubrimiento 21 partes  (una cota SUPERIOR, certificada arriba)
    relajación       7   (una cota INFERIOR, dual racional exacto --
                          fraccionaria, así que no es un recubrimiento construible)
    óptimo entero    7   (DEMOSTRADO por ramificación y acotación)
```

Tres números, tres estados, y las etiquetas viajan con ellos.
`CoverSpec(candidates=...)` es **obligatorio** para esto y se rechaza en vez de
adivinarse: un recubrimiento solo es minimal relativo a lo que estabas
dispuesto a usar.

Tres formas de salir mal, reportadas como tres cosas distintas:

| Qué está mal | Qué vuelve |
|---|---|
| una parte no es clique | **no concluyente**, con los pares ofensores nombrados —eso es un enunciado sobre el grafo, no sobre el recubrimiento, y no se escribe certificado |
| una arista está cubierta dos veces | **REFUTADO**, nombrando las aristas, y señalando que `exact=False` haría de los mismos datos un recubrimiento válido |
| una arista está cubierta cero veces | **REFUTADO**, nombrando las aristas |

Encontrar una partición mínima en cliques es NP-duro y deliberadamente no es lo
que esto hace. Trae la tuya, de lo que sea que la encontró.

**Un cambio de una partición que recibiste** se certifica como cambio, no solo
por su resultado. `CoverSpec(..., repair={"before": {propietario: parte},
"withdraw": [...], "insert": {propietario: parte}, "frozen": [...], "new":
[...], "balance": k})`: los propietarios retirados existen y se retiran una
vez, ningún congelado se toca, las piezas insertadas cubren EXACTAMENTE lo
liberado (más lo declarado nuevo), el saldo es el declarado y la cubierta
final es válida. Una cubierta final puede ser válida y el cambio rechazarse
igual -- un congelado reemplazado, o una pieza que toma una arista de un
propietario no retirado solo porque la arista está en el grafo. En K4,
`abc, ad, bd, cd -> abd, ac, bc, cd` se rechaza con `abc` congelado y se
acepta con `cd` congelado; `verify` rederiva el cambio completo desde el
certificado.

`repair=` es un dict para un cambio o una LISTA para una secuencia: el primer
paso lleva `before`, cada uno de los siguientes parte de la partición que dejó
el anterior (con los propietarios como quedaron nombrados ahí), y un
propietario congelado en algún paso queda congelado en todos los siguientes --
una congelación de un solo paso es otro contrato. Un cambio rechazado es
REFUTADO con un certificado `repair_refusal`: el detalle nombra el paso, la
arista y el propietario (`cover.repair.takes_other`), o el saldo
(`cover.repair.balance`), y `meta.repair_problems` lista las claves -- un
rechazo de ESTOS datos, no una prueba de que ningún cambio sirva.

---

**`--minimum`: el óptimo, no una cota.** Con `candidates` (cliques de
`cliques_of`, por ejemplo), `cover --minimum` demuestra el MÍNIMO número de
candidatos que parten el universo (que lo cubren, con `exact=False`) por una
recurrencia sobre máscaras -- el menor elemento restante debe estar en alguna
parte elegida, así que ramificar sobre sus candidatos no pierde nada. El
certificado `recurrence_table` lleva cada estado que alcanzó la recurrencia,
con su valor y su elección, y `verify` comprueba cada uno contra sus hijos:
optimalidad y exhaustividad, sin solver
(`examples/clique_partition_minimum.py`: el octaedro necesita cuatro cliques).
Hasta 62 elementos; `--max-states` acota la tabla.

**Una cubierta rechazada también queda sellada** *(0.41)*. Partes que omiten,
repiten o inventan un elemento devuelven un certificado `cover_refusal`: los
mismos datos y los elementos en falta, que `verify` vuelve a contar
(`examples/cover_refused.py`). En una secuencia de reparaciones `max_size`
acota la partición FINAL; con `max_size_each_step=True` acota además la
recibida y la que deja cada paso, y se nombra el paso que lo incumple.

**Una reparación rechazada queda sellada.** Una reparación no admisible
devuelve un certificado `repair_refusal` -- el cambio, el paso que falla y por
qué -- y `verify` vuelve a ejecutar la misma comprobación y exige el mismo
rechazo (`examples/repair_refused.py`).

`cover --minimum` dice además la cota de la relajación LP junto al mínimo, y la
brecha entre ambos: el número de cubierta exacto y lo que alcanza un argumento
fraccional, en una sola salida.

**Más allá de la recurrencia: SAT con prueba.** `cover --minimum --sat` --
que se toma solo pasados los 62 elementos -- y `cover --maximum` (un
empaquetado: los más candidatos disjuntos dos a dos; un MATCHING de
hipergrafo) encuentran el óptimo por SAT (pysat propone, si está instalado) y
devuelven un `sat_optimum`: los candidatos elegidos, contados, y una prueba
DRUP que refuta la propia codificación de certo de una parte menos (una más,
en un empaquetado), recodificada y comprobada por `verify` sin solver
(`examples/triangle_cover_sat.py`). Un `HypergraphSpec` corre aquí como
empaquetado (matching) o cubierta (transversal), y `exists --max-parts k`
acepta un transversal: tau > k por DRAT.

**Lo mismo desde la API.** `certo.api.run("cover", spec, maximum=True)`,
`minimum=True` y `sat=True` son `--maximum`, `--minimum` y `--sat`, y un
`HypergraphSpec` se lee según el comando bajo el que corre: bajo `cover` un
matching es un empaquetado y un transversal una cubierta, bajo `exists` un
transversal es una cubierta, y en otro caso es su programa 0-1. Hasta 0.31 la
API convertía todo hipergrafo en su programa antes, y `cover` lo rechazaba.

**Un empaquetado por tabla (0.33).** `cover --maximum` hasta 62 elementos es
la recurrencia de empaquetado sobre máscaras -- `g(M) = max(g(M - e), 1 +
g(M - C))`, el menor elemento sin usar o en exactamente un candidato elegido
-- con su tabla entera como certificado, sin solver (`recurrence_table` con
`problem: packing`, `examples/packing_table.py`). `--sat`, o más de 62
elementos, toma la ruta SAT con prueba DRUP, como antes.

## Construir, ensamblar, conservar

### `certo synth`

**Pregunta** — ¿Existe un objeto con estas propiedades?
**Spec** — `SynthSpec`
**Responde** — el objeto, más los contraejemplos que lo forzaron; o que no
existe ninguno
**Certificado** — `cegis` para un objeto, `cegis_none` para ninguno; ambos
vuelven a resolver
**No establece** — un teorema. `synth` busca sobre un dominio **acotado**, el
banner dice `CANDIDATO SINTETIZADO -- búsqueda ACOTADA`, y eso es un
descubrimiento.

**La negativa también se certifica** (`examples/synth_none.py`). Cuando no
queda implementación, el certificado lleva las restricciones de la
implementación con el contrato instanciado en cada contraejemplo -- una
implicación por entrada, con auxiliares frescas cada vez -- y `verify` vuelve
a resolverlas como insatisfacibles. Cada instancia solo especializa el
contrato, así que "no existe" vale para todo el dominio de entradas del spec.
La línea de alcance dice sobre qué implementaciones y entradas.

`--prove-candidate` encadena el enunciado general:

```
$ certo synth examples/synth_prove_identity.py --prove-candidate
CANDIDATO SINTETIZADO -- búsqueda ACOTADA  [sat]
    A = 2
    B = -2
DEMOSTRACIÓN SIMBÓLICA UNIVERSAL: PASA  [unsat]
```

El certificado combinado lleva ambas mitades y `verify` comprueba cada una por
separado, porque dicen cosas distintas. El spec tiene que **declarar** cuál es
el enunciado general, porque no es derivable: suele cambiar el dominio *y el
tipo*. La búsqueda corre sobre enteros acotados y la demostración sobre los
reales, que es donde la aritmética polinomial es decidible.

**Sobre qué es la búsqueda.** `SynthSpec(scope={"model": ..., "relaxed":
[...], "counterexamples": "realisable" | "relaxation"})` lo dice con el
resultado: qué modelan las fórmulas, qué sobreaproximan y si un contraejemplo
es un objeto real. Viaja en el certificado; `verify` y la línea de alcance lo
repiten, y un `cegis_none` sobre una relajación dice que "ningún candidato"
refuta el contrato RELAJADO, no el objeto. Un objeto hallado se comprueba con
solver (`with_solver`), nunca `solver_free`. El callback `on_round` ahora
también recibe la ronda ACEPTADA (`"accepted": True`, `"counterexample":
None`), así que se llama `iterations` veces; `--trace` la imprime.

**Qué obligación, y el mejor candidato.** `correctness={"access": ...,
"payment": ...}` es un contrato con partes con nombre, y cada contraejemplo de
la traza dice cuál `breaks`. `minimize=expr` (o `maximize`), una expresión
entera sobre las variables de implementación, sigue pidiendo un candidato
mejor hasta que no existe: `synth_optimum` lleva el candidato que alcanza el
valor y la búsqueda refutada de uno mejor, ambos verificados y atados al mismo
contrato -- óptimo dentro de la plantilla y su dominio acotado, como repite el
alcance.

**Funciones, y los contraejemplos que deciden (0.34).** Una plantilla
(`certo.templates.polynomial(nombre, vars, grado, lo, hi)` o
`combination(nombre, términos, ...)`) pasada como `SynthSpec(templates=[...])`
hace que el objeto hallado sea una FUNCIÓN: sus coeficientes son variables de
implementación, y el resultado la nombra (`meta["functions"]`), optimizada con
`minimize` y probada sin cotas con `--prove-candidate`
(`examples/synth_template.py`). Cuando no existe candidato -- o nada mejor que
el óptimo -- el certificado nombra un conjunto MÍNIMO de contraejemplos
decisivos ("estas entradas lo fuerzan"), y `verify` comprueba que solo ellos
ya no dejan candidato y que ninguno se puede quitar. `--prove-candidate` ahora
funciona también tras `minimize` y `maximize`.

**Dos escalas, con nombre** *(0.35.1; el nivel superior cambió en 0.40,
abajo)*. En una síntesis optimizada `iterations`, `counterexamples` y `trace`
eran la búsqueda que HALLÓ el óptimo, y `rounds` todas las búsquedas juntas. Ahora van tipadas:
`last_candidate` (esa búsqueda) y `optimization` (`total_rounds`,
`improvements`, `path`, cada búsqueda, y `better_value_refutation`, la que no
halló nada mejor).

**Un verificador de dominio: el problema real, como programa** *(0.39)*.
`SynthSpec(domain_verifier=fn, domain_verifier_version="...")`: `fn` se llama
con cada candidato que el MODELO acepta, con `{nombre: valor}` (int,
Fraction, bool), y responde válido (`True`, `None`, `{"valid": True}`) o
inválido (`False`, o `{"valid": False, "counterexample": {...}, "reason":
...}`). Un candidato rechazado se excluye y la búsqueda sigue; un
contraejemplo dado también se aprende. El hash de la entrada, el del
resultado y la versión del verificador de cada llamada se unen a la traza
(`meta["domain_verifier"]`). Hallado: el certificado `cegis` registra la
última llamada, y `verify` dice que no se volvió a correr. Ninguno: la
refutación `cegis_none` lleva los candidatos rechazados como exclusiones, así
que es RELATIVA a las respuestas del verificador -- y lo dice. Un verificador
que lanza una excepción da no concluyente, nunca una refutación.
`examples/synth_domain_verifier.py`.


**Helpers sin cuantificadores** *(0.40)*. Un contraejemplo es una entrada
que NINGÚN valor de los helpers salva -- `exists x . forall h . not
correctness`, una consulta cuantificada, y z3 respondía `incomplete
quantifiers` o `canceled` en dominios de pocos valores. Cuando los helpers
aparecen solo en la corrección, la búsqueda ahora hace consultas simples: una
entrada que ningún helper CONOCIDO salva, y luego -- con esa entrada fija --
un valor de helpers que la salve; si no hay, es un contraejemplo real; si lo
hay, se une a los testigos y el ciclo pregunta de nuevo. La consulta
cuantificada queda como respaldo tras 64 intentos (`meta["helper_search"]`
dice cuántos testigos y si se volvió al respaldo). Los testigos son la
ESTRATEGIA, y el certificado `cegis` los guarda (`helper_witnesses`): `verify`
comprueba con una consulta sin cuantificadores que cada entrada la salva uno
de ellos -- lo que se repite igual bajo carga -- y vuelve a la consulta
cuantificada si no cierran. Un testigo debe asignar exactamente los helpers
declarados. `examples/synth_helpers.py`.

**Lo que el resultado dice de sí mismo** *(0.40)*. Un candidato cuyo dominio
es VACÍO cumple todo contrato: el titular dice `VACUOUS`, el payload lleva
`vacuous`, y `verify` lo advierte diga lo que diga. `meta["input_domain"]`
dice qué entradas deja sin cota el dominio; si hay alguna, el resultado se lee
"vale en toda entrada del dominio" -- la comprobación las cubrió todas, y solo
la plantilla estaba acotada. Una síntesis no concluyente dice DÓNDE se detuvo
(`meta["stalled"]`: el paso -- candidato, contraejemplo, helpers,
cuantificada, verificador de dominio, rondas, reloj -- con la razón de z3, la
ronda, los tamaños, el rlimit gastado y el candidato que examinaba), y
`phases_ms` separa la búsqueda por paso. En una síntesis optimizada
`iterations`, `counterexamples` y `trace` son ahora TODAS las búsquedas
juntas (cada fila de la traza dice cuál); `last_candidate` guarda la que halló
el óptimo, y `better_value_refutation` las entradas que impiden un valor
mejor, con las pocas decisivas. `scope` acepta una `note` de texto libre;
`counterexamples` sigue siendo `SynthSpec.CE_REALISABLE` o `CE_RELAXATION`.

### `certo compose`

**Pregunta** — ¿Cómo ensamblo mis lemas en una demostración?
**Spec** — `ProofSpec`
**Responde** — el teorema, con cada lema o bien **enlazado** o bien nombrado
como **puente**
**Certificado** — `proof`; vuelve a resolver
**No establece** — ningún puente. Un puente se afirma, no se deriva, y se
reporta por nombre **cada vez que la demostración se verifica**.

Un lema dado por `proves=` se descarga y **enlaza**: lo que su certificado
cierra realmente *implica* el enunciado que se pasa al paso final. Un lema
demostrado para `x ≥ 1` y declarado como `x ≥ 2` se rechaza por nombre, en el
punto de ensamblaje, y no se emite nada.

Un lema dado por `certificate=` es un **puente**. Una prueba DRAT habla de
variables proposicionales llamadas `e0_1`; no habla de un número de Ramsey. El
paso de "esta codificación es insatisfacible" a "R(3,3) ≤ 6" es el *significado*
de la codificación, y ningún verificador puede confirmarlo. Así que los puentes
no se rechazan: se hacen visibles.

```
$ certo verify out/proof.json
  [ok] el paso final usa solo los lemas y las hipótesis del propio teorema
  [ok] nada entró en la demostración sin declararse
  AVISO: PUENTE: upper se afirma, no se deriva -- la prueba DRAT cierra...
  AVISO: lemas que el teorema no necesita: spare
```

El puente está en la cabeza del autor de todas formas. La diferencia es si el
lector puede verlo y sopesarlo.

El "NO necesarios" sale del propio núcleo insatisfacible del paso final, no de
una suposición. Espera que atrape más de lo que crees: sobre aritmética real
lineal Z3 rederiva la mayoría de lemas auxiliares por su cuenta, y los que
sobreviven como *necesarios* son precisamente los que llevan algo que la teoría
no alcanza.

Dos lemas *derivados* nunca pueden contradecirse —ambos son ciertos. Solo los
**puentes** pueden, y dos puentes que chocan hacen vacuo todo el teorema, lo
que se reporta por nombre.

**Un lema que certo no puede recalcular** — una sección de un artículo, un
resultado probado en otra herramienta — es
`p.cite("sec16", states=G <= b*s, source="Sección 16 de …")`. Entra al paso
final como cualquier lema, y el teorema queda entonces **relativo** a él: el
veredicto lo dice, y cada `verify` lista cada lema citado con su fuente y dice
si el paso final lo usó de verdad. Una cita necesita una fuente, y no puede
llevar un certificado propio — si lo hay, es un `lemma(..., certificate=...)`.

**Un certificado guardado se enlaza cuando certo puede leer lo que afirma.** Un
`lemma(..., certificate=...)` siempre fue un puente; ahora, cuando el
certificado es un `farkas`, un `unsat_core` o un `polynomial_nonneg`, se
comprueba que la negación del lema implique lo que el certificado refuta, y un
lema que enlaza es DERIVADO. Para `polynomial_nonneg` lo que afirma es la caja
(sin techo en un extremo abierto), la región y `poly >= 0`: un certificado en
`[0, 1]` enlaza con un lema sobre `[0, 1]`, no con uno sobre `x >= 0`, ni con
otro polinomio. `lemma(..., proves=NonnegSpec(...))` lo descarga en el lugar.
Lo que no enlaza sigue siendo un puente, como antes.

**Una prueba por casos** nombra sus casos: `p.case("pequeno", when=n <= 10,
proves=...)`, uno por rama. `compose` demuestra que los casos AGOTAN las
hipótesis -- `hipótesis -> when_1 o ... o when_k` -- con un certificado propio,
y `verify` comprueba que trate de estos casos y estas hipótesis. Un hueco
entre los casos rechaza la prueba con la instancia que cae en él.

**Prerrequisitos, y una cadena que no está cerrada.** `p.pending("access",
states=..., why="...")` declara un paso que la cadena necesita y nadie ha
probado; `p.lemma("payment", ..., needs=["access"])` dice que el pago no
significa nada antes del acceso. Un pago probado por sí solo sigue probado. Un
teorema que descansa en un paso pendiente -- directamente, o como prerrequisito
de un lema que usa, a cualquier profundidad -- se informa **NO CERRADO**, con la
cadena (`not_closed` en el certificado, recalculado por `verify`); la tarjeta
lo lista como pendiente y `status` lo cuenta como apoyado en pendientes.

**Contratos a través de una construcción** *(0.35)*. `compose` también
acepta un `ConstructionSpec`: grafos y recursos con nombres estables, y pasos
-- `lift`, `catalogue`, `credit`, `hosting`, `glue`, `certificate`, `cegis`,
`charts`, `substitution` -- cada uno comprobado desde los datos, en orden,
pudiendo usar lo que estableció uno anterior. Un certificado `construction`,
re-derivado por `verify` sin llamar a ningún constructor; los certificados
embebidos viajan dentro. Los campos están en SPECS.md; el ejemplo vertical:

```
$ certo compose examples/construction_split.json
PROVED  [unsat]
  CONSTRUCTION HOLDS: 7 steps (catalogue, cegis, certificate, credit, hosting, lift) ...
  [ok] split_catalogue catalogue    complete
  [ok] lift_t         lift         complete
  [ok] lift_s         lift         complete
  [ok] hosting        hosting      complete
  [ok] credit         credit       complete
  [ok] releases       certificate  with_solver
  [ok] releases_exist cegis        with_solver
```

Un paso que falla nombra su primera comprobación fallida -- "comparte una
arista con el packing del hijo: b-c", "falta(n) 1 ampliación(es):
R3_0+[0, 1, 2]", "las probabilidades suman 7/8, no 1" -- y no se escribe nada.

### `certo verify`

**Pregunta** — ¿Sigue siendo bueno este certificado guardado?
**Spec** — ninguno; toma una ruta de certificado
**Responde** — cada comprobación, pasada o fallida, más **los avisos repetidos**
**Certificado** — ninguno
**No establece** — que el spec siga coincidiendo. Si el archivo cambió desde
que se emitió el certificado, `verify` lo acepta y avisa: sigue siendo válido
por su cuenta, pero ya no corresponde a lo que hay ahora.

Los avisos son la parte que envejece bien. Una demostración vacua sigue
diciendo que es vacua; un barrido sigue diciendo qué no certificó; una
multiplicidad sigue nombrando su retículo. Meses después, solo con el artefacto.

Cada reporte termina con su **grado de comprobación**, una palabra en vez de un
`ok`: `complete` (cada paso re-derivado por la aritmética exacta de certo),
`with_solver` (re-derivado preguntándole de nuevo a un solver), `relative`
(válido, y apoyado en puentes, resultados citados o una simetría declarada,
listados), `partial` (parte no re-derivada -- un spec que no se pudo
reproducir, un predicado que nada certificó -- listada). `--json` trae
`degree`, `partial` y `assumed`. Para un contraejemplo, `verify` imprime
además qué hace cada fórmula en su punto, exacto; para un core, qué hipótesis
usó y cuáles no; para un certificado de Farkas, la combinación como
identidad; para un dual de LP, qué filas son justas y cuánto vale cada una, y `--md` lo da como tabla
para pegar en una demostración. `--tamper` agrega las falsificaciones
ESTRUCTURALES -- listas vaciadas y acortadas, índices fuera de rango,
subcertificados intercambiados, un valor reescrito en todas partes -- que es
como se encontraron los arreglos de 0.22.

**La ficha.** Tras las comprobaciones, `verify` imprime qué ES el resultado: su
tipo y grado, el rol y el eslabón de la cadena a la que pertenece, su alcance,
las hipótesis usadas y cuántas son citadas, de qué está PENDIENTE ("NO
establecido aquí"), y su procedencia -- versiones que lo produjeron y lo
verifican, esquema, id. Rol, eslabón y pendientes los declara el spec
(`s.role("consumer").link("paso 3").pending("CP7")`, o
`certo.card.declare(spec, ...)`, o `"card": {...}` en un spec JSON), viajan en
el payload como el campo opcional `card` -- así cuentan en el digest -- y se
marcan como DECLARADOS: nada de ellos se comprueba. `verify --json`, el `verify`
del MCP y `api` llevan la ficha entera, con intérprete y ruta del paquete.
Roles: `consumer`, `existence`, `refutation`, `finite_check`.

**Sobre ESTA obligación.** `verify CERT --obligation SPEC` agrega un chequeo:
el certificado es sobre la obligación que declara la spec, leída como la lee
el motor (`certo.obligation.same_obligation(cert, spec)` en la API). Para un
ideal, un nonneg, una suma de cuadrados, una cubierta, un CNF, un LP, una
síntesis (`cegis`, `cegis_none`, `synth_optimum`, `synth_proved`), una razón,
un resultante, un pico entero, un paso entre cotas y una cota paramétrica
*(0.35.1)* el certificado lleva la obligación entera y ambos lados tienen una
**huella** canónica
(`certo.obligation.fingerprint`, y `obligation` en `verify --json`); para una
prueba de `prove`, que guarda solo las hipótesis que usó, cada una se compara
por nombre, junto con la afirmación. Un certificado válido de `0 = 0` puesto
en lugar de tu afirmación se informa como tal, con las diferencias nombradas,
y `verify` sale con 1.

**Qué tipo de evidencia.** Cada resultado, la tarjeta y `status` dicen qué ES
el certificado: una prueba, una refutación, una identidad, un signo en un
dominio, un contraejemplo, un testigo, un objeto FACTIBLE (una cota, no el
óptimo), un óptimo LP, un óptimo, una cota de relajación, una comprobación
finita, una síntesis, una composición ... (`evidence` en el JSON y el MCP).

Un `--spec` que coincide por hash y está en otra ruta que la registrada es
una reubicación, dicha como tal, no una advertencia de que la spec ya no está.

**Falsificaciones coherentes (0.33).** `--tamper` agrega una tercera batería:
la afirmación cambiada Y sus metadatos ajustados para que cuadren -- una parte
duplicada con `size` aumentado, una afirmación movida con los cofactores
intactos, una cláusula quitada con la cabecera DIMACS recontada, un objetivo
subido junto con su valor declarado, un óptimo subido con la lista elegida
extendida. Cada una se detecta; la batería lo mantiene así. `verify
--obligation SPEC` además ata un `farkas_ray` suelto a tu programa: el sistema
de su carga contra tu `A x <= b`. Por MCP las mismas baterías son
`verify(..., tamper=true)` *(0.35.1)*, como datos.

**Enlaces no concluyentes** *(0.39)*. Una demostración compuesta, una
inducción o un enlace cuyo vínculo z3 respondió con `unknown` salía INVÁLIDO:
`entails` leía `unknown` como falso. Ahora `certo.certificate.entailment`
devuelve `(True | False | None, razón)`, un enlace que queda abierto es
`inconclusive` con la razón de z3, y un certificado anidado que no se pudo
volver a comprobar deja abierto a su padre, no fallido.

### `certo step`

**Pregunta** — De esta cota y estas sustituciones, ¿se sigue aquella cota?
**Spec** — `StepSpec`
**Responde** — para cada sustitución `x <= u`, que la cota es no decreciente
en `x` en la caja y que `u` se queda en el intervalo de `x`; luego, que la
conclusión está por encima de la cota sustituida donde se cumplen las
condiciones -- o el punto donde el paso falla, con la cota que SÍ se sigue
**Certificado** — `bound_step`, **sin solver**: cada regla un certificado
`polynomial_nonneg` de la función racional exacta de la que habla
**No establece** — nada fuera de la caja, ni un paso de otra forma que
"sustituir cotas superiores donde la cota es monótona, y comparar". Solo cotas
superiores; una cota inferior es una superior de `-D`.

Escrito por un paso que un usuario dio y su auditor detectó: de
`D <= B / (1 + B/n)` y `B <= y B1` concluyó `D <= y B1 / (1 + B1/n)`. La cota
es creciente en `B`, así que lo que se sigue es `y B1 / (1 + y B1/n)`, y las
dos difieren exactamente cuando `y != 1`; `certo step` refuta la primera en
`y = 1/2` y prueba la segunda (`examples/bound_step.py`). Certificar los
coeficientes que entraron al paso no lo habría detectado.

### `certo roles`

**Pregunta** — ¿Se pueden intercambiar estos roles sin cambiar el grafo?
**Spec** — `RoleSpec`
**Responde** — la permutación de los vértices que lleva el conjunto de aristas
sobre sí mismo y cada rol antiguo sobre el nuevo, y cada propiedad declarada
(`independent`, `clique`, `disjoint`, `complete_to`, `anticomplete_to`,
`neighbourhood_within`) antes y después
**Certificado** — `role_transport`, **sin solver**: se comparan conjuntos de
aristas
**No establece** — que los roles signifiquen lo que dicen sus nombres, ni nada
sobre otro grafo. Cuando no se halla permutación, eso es una búsqueda
exhaustiva y no un certificado.

`q' = q`, una identidad escalar, no dice si la configuración con los roles
nuevos es la misma configuración renombrada; un automorfismo que lleva los
roles dice exactamente eso, y cada propiedad se transporta con él. Da
`roles_after` y certo busca la permutación (una búsqueda por rol y grado, y
luego la comprobación), o da `mapping` y se comprueba.

### `certo bind`

**Pregunta** — ¿Da realmente el lema de Lean lo que supuso mi certificado?
**Spec** — `BindSpec`
**Responde** — si lo que dices que **provee** la declaración implica la
hipótesis sobre la que descansa el certificado
**Certificado** — `lean_binding`; vuelve a preguntar la implicación, así que no
es sin solver
**No establece** — que tu versión de la declaración sea fiel. Nada aquí lee
Mathlib. Es un **puente**, y `verify` lo dice siempre.

El fallo para el que existe: una cota certificada *suponiendo* la estimación
fina de conteo, y un `patCount_K4_le` empaquetado que usa densidad `<= 1` y da
algo inútil — descubierto tres módulos después, yendo a leer el enunciado.

```
$ certo bind examples/lean_binding.py
REFUTADO  [sat]
  PaperIV.MomentErrors.N1_from_counting NO provee lo que fine_count supuso
```

certo lee la procedencia del certificado, carga el spec del que salió, busca la
hipótesis nombrada en `discharges` y pregunta la implicación. Lo que cambia es
**cuándo** muerde —al vincular, mientras miras el enunciado— y que `status`
pueda contarlo.

**Un spec que se movió se reporta obsoleto** en vez de leerse como si no. El
certificado lleva el hash del archivo del que salió, y una vinculación
comprobada contra un enunciado que ha cambiado sería peor que ninguna.

**Lean lee la declaración.** Con `lean_project` y `lean_file` (o
`lean_module`) en el `BindSpec`, `bind` ejecuta Lean una vez: se registran el
tipo ELABORADO de la declaración, su hash y sus axiomas. Dos modos:

* **con `discharges`** -- la declaración aporta una hipótesis, como antes:
  `provides` sigue siendo tu transcripción, y la correspondencia es
  `user_asserted`; el tipo registrado detecta un enunciado que cambia.
* **sin `discharges`** -- la declaración ENUNCIA el certificado: certo
  regenera su propia exportación del certificado y le pregunta al kernel de
  Lean `type_of% @D = type_of% @Export := rfl`. Aceptado, sin `sorryAx`, el
  enlace queda DEMOSTRADO y `kernel_checked`; si no, REFUTADO -- una identidad
  correcta enlazada al teorema equivocado, o a uno cuya hipótesis cambió.

`verify --elaborate` (o `CERTO_LEAN_ELABORATE=1`) vuelve a ejecutar Lean y
rechaza un tipo que cambió. La importación de Mathlib hace que cada corrida
tome un minuto o más.

### `certo export`

**Pregunta** — Llévame esto a Lean
**Spec** — ninguno; toma un certificado o un spec
**Responde** — un spec como SMT-LIB2 o DIMACS; a Lean, cinco tipos: un
**certificado de Farkas lineal** y una **cota exacta de LP** como ejemplos
`linarith`, una **matriz entera** como matrices literales y las identidades
entre ellas, un **semigrupo afín** como sus teoremas de pertenencia,
apuntado, irreducibilidad y libertad, y un certificado **ideal** como un
`linear_combination` con sus cofactores
**Certificado** — ninguno
**No establece** — nada para los demás tipos: se rechazan en vez de escribirse
con esperanza. Cada exportador entró solo después de que su salida compilara
contra un Mathlib real.

**`--theorem NOMBRE`** escribe `theorem NOMBRE` donde estaba el `example`
anónimo (`NOMBRE_1`, `NOMBRE_2`... si hay varios), para que un archivo de
producción pueda usar el resultado; en un semigrupo, cuyas etapas ya son
teoremas con nombre, NOMBRE reemplaza el namespace `Certo`. Un identificador de
Lean, con partes separadas por puntos; lo que necesitaría escaparse se
rechaza. El enunciado no cambia, y la comprobación de correspondencia lo relee
igual.

    certo export cert.json --lean --theorem E11.incidence_B --out B.lean

```lean
set_option maxRecDepth 512 in
set_option linter.unusedVariables false in
example (x y : ℝ)
    (x_ge_1 : 1 - x ≤ 0)
    (y_ge_1 : 1 - y ≤ 0)
    : -2 + x + y ≥ 0 := by
  linarith only [x_ge_1, y_ge_1]
```

`linarith only` recibe exactamente las hipótesis que usó el certificado, y
`maxRecDepth` crece con ellas: una combinación de 169 filas se detenía en la
profundidad por defecto de Lean con cada paso correcto.

**Un semigrupo afín** sale en cuatro etapas, cada hecho decidido por Lean con
`decide` y cada consecuencia demostrada una vez en el archivo: (1) cada punto
mostrado en el semigrupo, por su combinación no negativa; (2) con una
graduación, el semigrupo es APUNTADO -- una combinación no negativa que da 0
es cero; (3) cada generador es IRREDUCIBLE -- no es combinación no negativa
de los otros -- por un funcional separador, y un generador en el cono de los
demás se omite y se dice; (4) para una matriz de generadores unimodular, su
inversa entera y el enunciado de que un punto está en el semigrupo
exactamente cuando sus coordenadas son no negativas: el monoide libre sobre
los generadores.

**Un certificado ideal** sale como un `example` cerrado por
`linear_combination` con los cofactores del certificado: Lean no busca nada,
`ring1` -- un procedimiento de decisión para identidades en anillos
conmutativos -- comprueba la identidad que certo ya comprobó. El anillo está en
el enunciado: datos enteros valen en todo anillo conmutativo
(`[CommRing R]`), un denominador necesita un cuerpo de característica cero
(`[Field K] [CharZero K]`), y un sistema inconsistente es `False`. Medido antes
de publicarse: 67 emisiones compilaron sin errores ni advertencias; pasados
120 términos `ring1` agota el presupuesto de Lean -- cinco veces el presupuesto
no los salvó -- así que pasados 100 términos el archivo se rechaza, y también
una identidad cuya afirmación se expandió a `0 = 0`. El texto se relee y se
compara con el certificado: cada hipótesis, la afirmación, el anillo, los
cofactores.

Compilar muestra que un archivo es coherente consigo mismo, no que sus datos
sean los del certificado. Así que los DATOS se releen del texto emitido y se
recalculan: los generadores en el orden del certificado (y ese orden
nombrado), la dimensión, la graduación, cada pertenencia, cada separador
separando a su generador y la inversa entera invirtiendo. Un archivo editado
en cualquiera de ellos se rechaza. Que los generadores sean el cono del
paper, en el orden del proyecto, es lo que `bind` ata.

Todo lo demás que certo solía emitir era andamiaje que no compilaba, y un
archivo Lean que no compila es peor que ninguno: cuesta una compilación
descubrirlo. Donde los multiplicadores ya están verificados y `linarith` decide
el fragmento en que vive el objetivo, la exportación es fiable; en todo lo
demás el certificado es el entregable, y lo que una formalización necesita de
él son los números y el enunciado, que están ambos ahí.

`certo status` escanea un directorio en busca de enunciados Lean de la forma
`theorem foo : True := by`, así que un archivo hueco dejado por un flujo
anterior se encuentra en vez de darse por desaparecido.

### `certo ledger`

**Pregunta** — ¿Qué corrí el mes pasado?
**Spec** — ninguno
**Responde** — un registro de solo-añadir, re-verificable
**Certificado** — ninguno
**No establece** — nada; guarda rutas y digests, nunca copias.

```bash
certo opt spec.py --cert c.json --log --note "cota K6" --tag paper
certo ledger verify
```

```
  [ok] 2026-09-16T00:45:23  core     núcleo de 4 fórmulas
  [!!] 2026-09-16T00:45:25  opt      digest 3653579e... != registrado 681631ea...
  2 entradas: 1 verificada, 0 FALLIDAS, 1 cambiada desde que se registró
```

**Solo-añadir**: una ejecución posterior que contradice a una anterior es una
línea nueva, no una edición. **Sin copias**: solo la ruta y el digest de cada
certificado, así que un certificado manipulado o ausente aparece como fallo en
vez de duplicarse silenciosamente en el registro.

---

## Puntos de entrada y contabilidad

### `certo ask`

**Pregunta** — Corre lo que este spec pida, sin más
**Spec** — cualquiera
**Responde** — lo que produzca el comando enrutado
**Certificado** — lo que produzca el comando enrutado
**No establece** — nada extra; el enrutado cambia quién responde, no qué
significa la respuesta.

Un punto de entrada que carga un spec, lee su tipo y corre el comando al que
ese tipo pertenece. `certo what` es el mismo comando.

### `certo find`

**Pregunta** — ¿Está en certo, y dónde?
**Spec** — ninguno: lo que necesitas, en tus palabras, en inglés o español
**Responde** — los comandos, opciones, campos de spec, tipos de certificado y
funciones de la API de Python que coinciden, el mejor primero, cada uno con
cómo llamarlo. `--exact NOMBRE` devuelve un contrato: un comando con sus
opciones y las de la API, un spec con sus campos y valores por defecto, una
opción, un campo o un tipo
**Certificado** — ninguno
**No establece** — que lo que lista pueda responder tu instancia. La búsqueda
es léxica, sobre texto derivado del código; un resultado es un lugar para
leer, no una ruta.

```
$ certo find "un polinomio no negativo en un intervalo" -n 2
  nonneg                         command    is this polynomial >= 0 on a box -- or on the part a region cuts?
                                            certo nonneg SPEC
  sos                            command    Is this polynomial non-negative everywhere?
                                            certo sos SPEC
$ certo find --exact opt.round
opt --round  (flag)
  with an integer objective (integer coefficients on integer variables): also certify ...
  use          certo opt SPEC --round
```

La mayor parte de certo son opciones y campos, no comandos, y los agentes
reconstruían lo que una opción ya hacía: `opt --round` a mano, un extremo
racional donde `NonnegSpec.region` escribe el algebraico exacto. El índice se
construye desde el parser de argumentos, la tabla de rutas, las dataclasses de
los specs (con los comentarios de sus campos), los verificadores y la API
pública, así que no puede desviarse de lo que se publica. `--json` da las
filas; por MCP es la herramienta `find`.

**Un veredicto, no solo un ranking.** `find` ahora responde `found`,
`not_available` (certo no hace esto: por qué, y qué usar en su lugar) o
`not_in_certo`, y cada resultado lleva su `confidence`, las palabras que
`matched`, lo que NO establece (de este archivo), un `example`, y su `call`
para cada superficie -- la línea de la CLI, la herramienta MCP,
`certo.api.run`. Se indexan los métodos de los specs (`ProofSpec.pending`).
`find --spec FILE` lista qué se puede hacer con ese spec: cada comando que lo
acepta, cómo se lee ahí, y qué saber antes de correrlo.

### `certo commands`

**Pregunta** — ¿Qué comando responde qué pregunta?
**Spec** — ninguno
**Responde** — esta página, en tu terminal, en tu idioma
**Certificado** — ninguno
**No establece** — que un comando listado pueda responder *tu* instancia.
Enruta por la forma de la pregunta, no por si el problema está al alcance.

```
$ certo commands
  ¿CUÁN GRANDE, CUÁN PEQUEÑO, CUÁNTOS?
    certo opt                          ¿Cuál es el óptimo, exactamente?
    certo order                        ¿DECAE este término en n, o es Theta(1)?
```

Esto existe por un fallo que vale la pena registrar. `certo order` salió en
0.5.0 con su propia sección, ejemplo y dos filas de tabla. Un usuario pasó una
sesión escribiéndolo a mano en Python tres veces, y luego lo pidió como *la
única función que querría en 0.7*. Había buscado "asintótico" y "decae"; el
comando se llama `order`.

Así que `certo asymptotics` y `certo decays` ahora lo ejecutan, la línea de
ayuda encabeza con *"¿DECAE este término en n?"* en vez de con el exponente, y
`lint` nombra el comando cuando una afirmación divide por un producto de
símbolos —la forma de una pregunta de magnitud, que `prove` no puede responder.
Ese disparador es deliberadamente estrecho: **dos o más** símbolos distintos con
exponente negativo, porque uno es demasiado común para significar algo. Sobre
los ejemplos publicados dispara cero veces.

`certo what <comando>` hace la misma pregunta sobre un solo comando: su spec,
su motor, el tipo de certificado y el nivel.


### `certo promote`

**Pregunta** — La mirada barata dijo que sí. ¿Coincide la corrida certificada?
**Spec** — ninguna; el registro que escribió `--explore --record FICHERO`
**Responde** — la corrida certificada, y si coincide con lo explorado
**Certificado** — el de la corrida certificada
**No establece** — nada que la corrida certificada no establezca por sí misma.

    certo parametric spec.py --explore --record prueba.json   # segundos
    certo promote prueba.json --cert demostrado.json          # paga, una vez

**Primero explorar.** Casi todo el tiempo que certo dedica a una pregunta
difícil se va en el certificado, no en la respuesta. Un LP toma 1,3 ms en punto
flotante y segundos por la reconstrucción exacta. Un óptimo entero que HiGHS
encuentra en un segundo le tomó más de una hora al branch and bound. Mientras
se busca una ruta, la mayoría de esas respuestas se descartan. `--explore`
responde la misma pregunta por el camino barato, en `opt`, `mixed`,
`parametric` y `sweep`:

| | Qué hace `--explore` |
|---|---|
| `opt`, `mixed` | el valor del LP o MILP en punto flotante, sin ruta exacta |
| `parametric` | el LP resuelto en punto flotante en una grilla de la caja o del rayo (dentro de la región), comparando el claim en cada punto |
| `sweep` | una muestra aleatoria, con semilla, de la familia |

**Lo dice.** El estado es `explored` y el veredicto `likely`, nunca `proved`.
No hay certificado, y el código de salida es `2`, así que un script lo trata
como la respuesta sin certificar que es. Los demás comandos corren
certificados, y lo dicen. **Se propone una forma cerrada para un valor en
flotante** -- `10.66666656` como `32/3`, `1.6180339887` como
`(1 + sqrt(5))/2` -- por PSLQ (`mpmath.findpoly`), solo como racional pequeño
o irracional cuadrático, y solo cuando la coincidencia es significativa para
su tamaño: una CONJETURA, en `meta["closed_form"]`, y `promote` dice si el
valor exacto era ese. Con siete dígitos, cerca de un número aleatorio de cada
cien recibe una propuesta, y por eso nunca es más que una. **Un contraejemplo se sigue certificando cuando es
barato.** Un claim paramétrico que falla en un punto muestreado se resuelve de
nuevo exactamente en ese punto, y vuelve `refuted` con el certificado de esa
instancia: un "no" es barato de certificar, y el "sí" es lo que cuesta. **El
punto flotante puede equivocarse** cerca de un óptimo degenerado o en el borde
de una tolerancia, y por eso `promote` informa si la corrida certificada
coincide en vez de suponerlo. Por MCP, la mirada barata es `explore=true` en
esas cuatro herramientas.

### `certo pack`

**Pregunta** — Miles de archivos de certificados: ¿pueden ser un solo
archivo, con cada certificado todavía legible por separado?
**Spec** — ninguna; un directorio de certificados
**Responde** — un `.zip`, cada miembro comprimido por su cuenta, con un
`manifest.json` de nombres, digests, tipos y cajas
**Certificado** — ninguno propio; `verify` comprueba cada miembro y el
manifiesto
**No establece** — nada sobre un miembro más allá de lo que establece
verificarlo. Empaquetar mueve bytes.

    certo pack out/familia -o familia.zip
    certo verify familia.zip --jobs 4
    certo verify "familia.zip#caja0412.json"

Medido sobre ocho certificados de caja de un mismo programa, 1,3 MB de JSON:
gzip por archivo es 7,8 veces más chico, y un zip también, pero en UN solo
archivo, así que listar un directorio de nueve mil deja de tardar minutos. xz
gana otro tercio a cincuenta veces el tiempo. Compartir el programa entre
cajas ganaba 1,4 veces, y nada encima de la compresión, así que no se hace. Un
certificado suelto también se puede comprimir: `--cert x.json.gz` escribe
gzip, y todo lo que lee un certificado lo lee (`verify`, `atlas`, `status`,
`repro`, MCP). El digest es sobre el contenido, así que comprimir no cambia
nada de lo que dice un certificado. `atlas` acepta `familia.zip#miembro`
dondequiera que acepta una ruta.

### `certo batch`

**Pregunta** — Cientos de specs pequeños: ¿pueden correr sin un proceso cada
uno?
**Spec** — ninguno; un comando y un directorio de specs
**Responde** — una fila por spec, en el orden del directorio: veredicto,
tiempo, y el certificado escrito junto a los demás, con el nombre del spec
**Certificado** — uno por spec, cada uno autoverificado igual que una corrida
sola
**No establece** — nada sobre los specs en conjunto. Un batch son muchas
corridas separadas; unir cajas en un enunciado es `atlas`, y "cada uno
exactamente una vez" es `status --manifest`.

    certo batch parametric pieces/ -o pieces/certs --jobs 4

179 piezas de lemas eran 179 procesos, cada uno pagando el intérprete y los
imports por veinte milisegundos de trabajo. `--jobs N` usa N trabajadores,
cada uno arrancado una vez; un trabajador que muere al arrancar (un gancho de
`site` hace eso en algunas máquinas) ve sus specs corridos en este proceso en
vez de perdidos.

### `certo mcp`

**Pregunta** — Reinstalé certo. ¿Qué servidores MCP siguen corriendo el código
viejo?
**Spec** — ninguna
**Responde** — la versión instalada y cuándo se instaló, y cada servidor MCP de
certo con cuándo arrancó, marcando como **viejos** los que arrancaron antes de
la instalación
**Certificado** — ninguno
**No establece** — nada sobre las respuestas de un servidor. Lee la tabla de
procesos.

    certo mcp status
    certo mcp restart          # muestra qué detendría
    certo mcp restart --yes    # detiene los viejos y los huérfanos; --all, todos

Un servidor MCP lo arranca su cliente y conserva el código que cargó. Después
de un `pip install` sigue respondiendo como la versión vieja, y se mezclaron
resultados de dos versiones sin que nadie lo notara. certo no puede arrancar un
servidor, porque solo el cliente puede, pero puede detener los viejos para que
el cliente arranque unos nuevos: `/mcp` en Claude Code, o reiniciar Claude
Desktop. Listar es lo que hace por defecto, porque detener un servidor corta la
sesión de ese cliente con él. Y cada respuesta MCP trae `certo_version`, más
`stale: true` con un aviso cuando el código del servidor es más viejo que el
paquete instalado.

**Toda llamada tiene un plazo.** Cada llamada a una herramienta corre bajo un
plazo de ejecución (`CERTO_MCP_CALL_S`, 600 s por defecto) que leen todos los
motores, así que termina con TIEMPO AGOTADO y lo que tenía; a una llamada que
no vuelve 15 s después la responde el vigilante, y con dos llamadas así todavía
corriendo el servidor rechaza trabajo nuevo (`CircuitOpen`) hasta que terminen
o se reinicie. `timeout_ms` conserva su significado: el presupuesto de una
llamada al solver.

Un servidor **huérfano** es uno cuyo cliente ya no existe: nadie podrá volver a
hablarle. Desde 0.26.2 un servidor termina cuando termina su padre (un padre que
termina en los primeros segundos es un lanzador y no se vigila;
`CERTO_MCP_NO_PARENT_WATCH=1` apaga la vigilancia), `status` marca los
huérfanos de versiones anteriores, `restart --yes` los detiene, y `certo
doctor` cuenta los servidores en marcha, viejos y huérfanos.

### `certo repro`

**Pregunta** — ¿Qué necesita un árbitro para rehacer esto?
**Spec** — ninguno
**Responde** — un paquete: spec, certificados, versiones y hashes
**Certificado** — el paquete mismo
**No establece** — que la máquina del árbitro coincida. Coincidirá, para
nuestros motores; un predicado de `sweep` que llama a scipy queda fuera de esa
garantía.
