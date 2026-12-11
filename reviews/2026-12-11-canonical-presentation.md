# Review of scope, hole order and source equality

The kernel client checks two repeated holes in a value beneath a unary constructor binder. Replacing the bound constructor by an ambient constructor changes the expected operation from two holes to one. The client computes both expected trees independently of the compiler. It also compares a binary projection with a nullary function on different closed inputs. Changing from coordinate one to zero reverses the equality. [Client](2026-12-11-canonical-cuts.lean)

The extractor keeps the root even when it is a proper type. Every cut therefore occurs strictly below the root. The independent size bound includes cut subtrees crossing several binders. The substitution theorem keeps all higher-kind free heads rigid. For a suppressed root cut at an ambient variable it requires that the variable be preserved. The recursive compiler must treat a free formal argument separately for this reason. The separate locally nameless implementation checks substitutions and beta reduction using its own evaluator. [Cut theorem](../formal/FrontierResearch/Lowering/CanonicalCutSubstitution.lean) · [Experiment](../experiments/records/E001.md)

Run `lake env lean ../reviews/2026-12-11-canonical-cuts.lean` in `formal/` after the project build.
