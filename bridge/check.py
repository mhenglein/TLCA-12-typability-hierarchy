"""Build the comparison, print dependencies and replay one export twice."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "2225cccf2680b0c17fd527a4fefc0938a7318b00"
UPSTREAM = "https://github.com/Galuisss/fomega-typability-lean.git"
CORE = [
    "FomegaCollapse.collapse", "TLCA12.encodeConv", "TLCA12.encodeTyping",
    "TLCA12.readFits", "TLCA12.lowerRanked", "TLCA12.lower", "TLCA12.collapse",
    "TLCA12.typable_iff", "TLCA12.Controls.openInput", "TLCA12.Controls.polymorphic",
    "TLCA12.Controls.illKinded", "TLCA12.Controls.detour",
    "TLCA12.satOpen", "TLCA12.fromSaturated", "TLCA12.toBinary", "TLCA12.saturated_iff",
    "TLCA12.Paper.projections", "TLCA12.Paper.client",
    "TLCA12.encodeRanked", "TLCA12.toSaturated", "TLCA12.Controls.partialApplication",
]
BOUNDARY = ["TLCA12." + name for name in ("encode_m₁", "m₁_omega_endo", "m₁_f1_closed",
                                          "m₁_f1_typable",
                                          "m₁_no_f1_endo", "identity_f1_endo")]
EXTRA = ["TLCA12.Consequences." + name for name in
         ("original", "noCritical", "pair", "last", "canonical", "twoProjections")]
EXTRA += ["FrontierResearch.Lowering.FiniteMixedClients.whole_program",
          "FrontierResearch.Lowering.LiveLast.boundary", "FrontierResearch.Lowering.LiveLast.collapse_iff",
          "TLCA12.Paper.repaired", "TLCA12.Paper.finalIdentity"]
EXTRA += ["TLCA12.Requests." + name for name in ("compatible", "twoBare", "probe", "control")]

SMALL = ["TLCA12.Small." + n for n in (
    "exact_order", "endomorphism_omega", "node_count", "closed", "normal", "orderZero",
    "Identity.reduce", "Identity.negative", "Identity.positive", "Identity.exact_order",
    "Identity.nodes", "Identity.closed", "Identity.normal", "Identity.ordinary",
    "Left.self", "Left.impossible", "lower", "upper", "remaining",
)]
SMALL += ["TLCA12.MinBound." + n for n in (
    "balance", "endBound", "neutral_endAt_zero", "unused_endAt_zero", "spineBound", "spine_iff",
)]
SMALL += ["TLCA12.MinBoundCut.spine_endAt_nodes", "TLCA12.MinBoundEight.many",
          "TLCA12.MinBoundEight.low_lt_eight"]

NETWORKS = ["TLCA12.Network." + name for name in (
    "schedule", "exactOrder", "lower", "circuit", "Circuit.exactEnd",
    "hierarchy", "finiteOrder", "classification", "normalCriterion", "asArrows",
    "independent", "edge", "spectrum", "unrestrictedSpectrum",
    "Checks.diamondBound", "Checks.twoCycle", "Checks.loop", "Checks.empty", "Checks.oneEdge",
)]

INTERFACES = ["TLCA12.Interface." + name for name in (
    "collect", "backward", "directed", "forward", "observeNetwork", "shape",
    "truncate", "preserve", "obstruction", "arrow", "endomorphism", "witnessNeedsQuantifier",
    "Matches.observe", "Shows.read", "Shows.matches", "sameEnd", "noShape",
    "keep", "descend", "route", "extend", "recover", "strict", "criterion",
    "Checks.markedCycle", "Checks.missed", "Checks.nested",
)]

COST = ["TLCA12.Cost." + name for name in (
    "adequate", "Proof.sub", "Proof.split", "Proof.application", "Proof.view",
    "View.fresh", "link", "thread", "extract", "unrolled", "expand", "lower",
    "uniform", "upper", "firstOrder", "rawGap", "polynomial", "separation",
    "Written.charged", "writable", "writtenLower", "writtenIteration", "writtenUpper",
    "hierarchy", "adjacent",
)]

HEIGHT = ["TLCA12.Tower." + name for name in (
    "extract", "lower", "size", "form", "high", "heightGap",
)]

COLORS = ["TLCA12.Color." + name for name in (
    "lookup", "real", "namedOk", "Simple.seen", "Simple.rigid", "readCoat",
    "decode_atom", "decode_coat", "decode_tree", "realize", "bare", "padded",
    "exactAtoms", "choose", "common", "preserve", "strict", "criterion", "literal",
    "reflect", "noCoercion", "relay", "implementations",
    "Checks.separate", "Checks.repeated", "Checks.missed",
)]

SHARED = ["TLCA12.Shared." + name for name in (
    "Table.bounds", "ProofAt.charged", "Table.append", "Table.fields", "collect",
    "allocate", "build", "adequate", "Rule.subject", "Table.split", "ProofAt.twice",
    "Table.ap", "Table.lam", "linear", "rawLower", "gap", "hierarchy",
)]

OFFSETS = ["TLCA12.Offset." + n for n in (
    "free", "Product.swap", "bySteps", "possible", "restrict", "bindAll", "lower",
    "iff_order", "acyclic_iff", "start", "relay", "runs", "backwards", "hierarchy",
    "Between.iff_order", "Between.hierarchy", "Between.criterion", "Between.normal",
    "classification", "Completes.test", "Separate.realize", "pathBounds", "pathCriterion",
    "covers", "schedule_iff", "trailEquivalence", "commonList", "leastList",
    "Fan.admit", "Fan.cut", "Fan.align", "Fan.noLoop", "Fan.duplicate", "Fan.clash",
    "notLoop", "Fan.fan", "Fan.exact", "Composition.cut", "Composition.cancel",
    "Composition.specialize", "Composition.loop", "Composition.sameOrder",
    "Composition.failure", "Composition.safe_iff", "Composition.exact",
    "Examples.shifted", "Examples.noJoint", "Examples.stillAligned", "Examples.cyclic",
    "Examples.localTest", "Examples.deepFailure",
)]
OFFSETS += ["TLCA12.Offset.Rejoin." + n for n in (
    "fork", "Fork.split", "Fork.unit", "Fork.tails", "Fork.next_eq", "Fork.force",
    "Fork.peel", "typingIn", "normal", "forbidden", "Exact.test", "Exact.ordinary",
    "Feeds.cut", "Routing.compile", "failure", "criterion", "same", "normalTest",
    "necessary", "descent", "normalDescent",
)]
OFFSETS += ["TLCA12.Offset.Dual." + n for n in (
    "residual", "synchronize", "longest", "ready", "obstruction", "Table.run_raise",
    "Table.preimage", "Table.cover", "Literal.test", "Literal.ordinary",
    "Route.complete", "Route.compile", "Route.failure", "balance", "fork",
    "Single.peel", "Single.mismatch", "Single.failure", "conflict", "failure",
    "noFailure", "schedule_iff", "greedy", "criterion", "normalTest", "necessary",
    "descent", "normalDescent", "chainAcyclic", "chainFailure", "chainCriterion",
    "layer", "twoLetters",
)]
OFFSETS += ["TLCA12.Offset.Cyclic." + n for n in (
    "stable_of_edgeless", "unitLoop_stable_iff", "unitLoop_growing_of_lt",
    "unitLoop_not_growing_of_le", "unitLoop_dichotomy", "ceiling", "lengths",
    "growing_not_acyclic", "dropMono", "comparableLeft", "divides", "alignedBelow",
    "synchronize", "projected", "realize", "prodSub", "prodFits", "tripleType",
    "leftType", "rightType", "tripleNormal", "tripleCut", "leftSteps", "rightSteps",
    "lastField", "impossible", "supply", "Wiring.compile", "mismatch", "split",
    "conflict", "leastPair", "Growth.counter", "counter", "failure", "schedule_iff",
    "criterion", "normalTest", "separation", "blockMono", "least", "noGrowth",
    "solve", "valid_iff", "scan_le", "scan_eq", "scan_iff", "checkPair_iff",
    "check_iff", "chain_alignment", "sharp", "scan_size", "canonical", "test_loops",
)]
OFFSETS += ["TLCA12.Offset.Return." + n for n in (
    "same_of_watch", "cancel", "overlap", "join", "compress", "twice_iff",
    "repeatable", "unbounded_iff", "compatible_path_iff", "Selection.normal",
    "Selection.forward", "Selection.read", "Selection.exists_lap",
    "Selection.transmit", "Selection.along", "Selection.arrow", "hierarchy",
    "obstruct", "select", "of_cross", "of_schedule", "necessary", "sufficient",
    "path_iff", "concat", "scan_iff", "check_iff", "loop_iff", "strict",
    "mismatch", "check_loops",
)]
OFFSETS += ["TLCA12.Offset.Fold." + n for n in (
    "split", "let_iff", "Fields.length", "Fields.fits", "Fields.read",
    "Fields.of_get", "shift", "lets_iff", "lookup", "restrict", "bind_iff",
    "pair_fits", "unit_typed", "pair_typed", "pack_fits", "pack_typed",
    "left_typed", "right_typed", "project_typed", "project_cut", "project_ren",
    "project_steps", "get", "fields", "unpack", "Layout.local_iff",
    "Layout.forward", "alone", "oneProjection", "expose", "Layout.reflect",
    "Layout.backward", "idle_iff", "Layout.exact_order", "Tour.val", "Tour.before",
    "Tour.pin_exists", "Tour.pin_spec", "Tour.atVisit", "Tour.segment", "Tour.lap",
    "Tour.feedback", "Layout.threshold", "Tour.threshold", "Tour.obstruct",
    "alternating", "no_simple", "strict", "Layout.project_lap", "Layout.feedback_iff",
)]
OFFSETS += ["TLCA12.Offset.Fold." + n for n in (
    "closeTwo", "app_split", "pair_core", "pair_normal", "pair_split",
    "tuple_split", "tuple_intro", "tuple_normal",
)]
OFFSETS += ["TLCA12.Offset.Fold.Walk." + n for n in (
    "renameSub", "twice", "renameSteps", "reduction", "substAgree", "unchanged",
    "plugRen", "supply", "takeField", "send", "Neutral.rename", "replace",
    "project_neutral", "plug_normal", "Route.move", "Route.along", "Route.arrow",
    "normal", "owner", "slot", "fits", "block", "upper", "recover", "extract",
    "program_normal", "forward", "backward", "expanded", "hierarchy", "obstruct",
    "strict",
)]
OFFSETS += ["TLCA12.Offset.Mismatch." + n for n in (
    "leftFit", "rightFit", "Range.conv", "Range.sub", "Range.ren", "Range.inst",
    "range_var", "templates", "sol_iff", "useAt", "encode", "lower_twice", "Link.gen",
    "rowAtFits", "rowAtName", "rowAtMatch", "rowAtCommute", "closedFixedAt", "runAt_seq",
    "MachineAt.realize", "realizeTwo", "inner", "recover", "singletonFit", "specialize",
    "realize", "Selector.fromConv", "Selector.chain", "Selector.move",
    "Selector.abstractTest", "Selector.properSub", "Selector.fitsPair", "Selector.pairSub",
    "Selector.fstC", "Selector.sndC", "Selector.cancel", "Selector.laws",
    "Selector.blendTypes", "Selector.links", "select", "characterize", "transport",
    "descendSlot", "lower", "criterion", "normalCriterion", "mismatchLowers", "bad_normal",
    "bad_typable", "bad_impossible", "no_schedule", "strict_sharing",
)]
OFFSETS += ["TLCA12.Offset.Adapter." + n for n in (
    "variable_iff", "encode", "recover", "decode", "exact_order", "transport", "table",
    "lookup", "field_iff", "openBody", "openRoute", "packed", "read", "build",
    "run_pack", "send", "extract", "supply", "forward", "backward", "equivalent",
    "compiler", "order_iff", "changeAlphabet", "incompatible", "Uniform.singleCopy",
    "liftWalk", "liftCycle", "shortSchedule", "shallow_iff", "sharing_iff", "gap",
    "constant", "prefix_of_cycle", "scheduled", "uniform_twice", "feedback",
    "successful", "hierarchy", "lower", "necessary", "criterion", "normalCriterion",
    "walk_iff", "failure_iff", "compatible_schedule", "compatible_sharing",
)]
OFFSETS += ["TLCA12.Offset.LongPath." + n for n in (
    "normal", "upper", "base", "scale", "splitThree", "inspect", "openNode",
    "finiteBound", "budget", "weights", "actProof", "observe", "through", "follow",
    "growth", "impossible", "same_weight", "short_weight", "same_length", "short",
    "finiteCost", "lower", "hierarchy", "obstruct", "callsSize", "sizeZero",
    "sizeSucc", "Route.append", "Route.take", "cycle", "fromTour", "uniform_iff",
)]
OFFSETS += ["TLCA12.Offset.Aperiodic." + n for n in (
    "same_side", "apart_side", "push_append", "load_same", "load_append", "fixed",
    "Machine.events_length", "Machine.events_add", "Machine.step_load", "Machine.simulate",
    "Machine.periodic_of_twice", "Machine.periodic_of_tour", "front", "window",
    "Machine.window_step", "Machine.finite_path", "Machine.route", "Machine.long",
    "Machine.advance", "Machine.orbit", "Machine.sequence", "Machine.tour_of_period",
    "Machine.tour_iff", "Table.moving", "Table.staying", "Table.stretch", "Table.shrink",
    "Table.periodic_iff", "Table.tour_iff", "finite_list", "pairs_all", "Machine.orders",
    "Machine.single", "Table.all", "Table.reduction", "Smart.zeros_succ", "Smart.split",
    "Smart.searches", "Smart.expose", "Smart.first", "Smart.zeros_add", "Smart.zeros_blank",
    "Smart.unique", "Smart.finite_bound", "Smart.turn", "Smart.start", "Smart.extend",
    "Smart.escape", "Smart.unframe", "Smart.no_period", "Smart.all", "Smart.counts",
    "Smart.arity", "Smart.long", "Smart.hierarchy", "Smart.no_tour", "Smart.separation",
)]
OFFSETS += ["TLCA12.Offset.Palette." + n for n in (
    "Codes.step", "Codes.path", "Codes.long_of_cycle", "Codes.read", "Codes.positive_iff",
    "Codes.cutoff", "Codes.long_iff", "Padding.common", "Padding.restore", "Instance.fit",
    "Instance.fitsExtend", "Instance.both", "localFixed", "localSub", "outerSub", "bindFits",
    "generalizeOne", "bindTyping", "specialize", "low", "feedSub", "feedFits", "chooseFits",
    "chooseSub", "projectionSub", "projectionRen", "mixFits", "mixSub", "chooseTest", "mergeFits",
    "atChoice", "family", "pickedAt", "skippedAt", "labelMachineAt", "interpolateAt", "dependency",
    "atFn", "atSpare", "atPast", "source_iff", "encode", "JointRange.conv", "JointRange.sub",
    "JointRange.ren", "JointRange.inst", "joint_var", "JointRange.templates", "Prefix.fit",
    "Prefix.finish", "openCall", "recoverCall", "decodeCalls", "selectGroup", "projectGroups",
    "decode", "finiteProd", "finiteSite", "compiler", "transport", "Groups.feeds",
    "Groups.forward", "Groups.backward", "Groups.make", "Groups.acyclic", "Groups.lower",
    "necessary", "lower", "criterion", "normalCriterion", "bounded_iff", "Groups.relabel_iff",
    "Groups.universal", "relabel", "reduction", "Chain.separated", "Chain.length", "Chain.acyclic",
    "Chain.reach", "Chain.exactLength", "Chain.descends", "Chain.nonuniform", "Shared.separated",
    "Shared.acyclic", "Shared.down", "Shared.original", "Shared.artificial",
)]
OFFSETS += ["TLCA12.Offset.Faces." + n for n in (
    "forward", "backward", "join_ok", "read_join", "join_act", "requests_missing", "requests_ok",
    "requests_act", "lookup", "node", "context", "inputs", "inputs_act", "Nodes.value_ok",
    "Nodes.query_ok", "Nodes.batch_ok", "Nodes.need_ok", "Nodes.need_dep", "Nodes.good",
    "Nodes.output_act", "Nodes.need_act", "Nodes.input_act", "link", "interpret",
    "Links.feed_ok", "Links.emit_dep", "Links.positive", "Links.outgoing_iff",
    "Links.answers_ok", "Links.challenge_dep", "Links.negative", "glue", "Coordinates.natural",
    "Coordinates.specializes", "Coordinates.ground_image", "Coordinates.choice_image",
    "Coordinates.images_fit", "Coordinates.fits", "Coordinates.face", "read", "realize",
    "template_change", "observe", "extract", "transfer", "templates_iff", "lower", "criterion",
    "normalCriterion", "bounded_iff", "Fork.cyclic", "Fork.grouping", "Fork.acyclic",
    "Fork.separated", "Fork.long", "Fork.exactCriterion",
)]
OFFSETS += ["TLCA12.Offset.LiftSite." + n for n in (
    "Mark.graph", "Mark.separate", "Mark.atPort", "Mark.path", "Mark.unbounded",
    "Mark.junctions", "Mark.project", "Mark.positive_iff", "Mark.long_iff", "Mark.input",
    "probe", "images", "bound", "trim", "appendFits", "appendLeft", "appendRight", "copies",
    "introBind", "elimBind", "Choice.low", "Choice.feedSub", "Choice.feedFits",
    "Choice.chooseFits", "Choice.chooseSub", "Choice.select", "readRow", "rowFits",
    "Copies.fitMix", "Copies.bigger", "Copies.fitPack", "Copies.pick", "Copies.factor",
    "Copies.supply", "Copies.term", "Copies.closed", "Copies.edge", "Mark.reduce",
    "Mark.realize", "Mark.extract", "Mark.templates_iff", "Mark.simple_iff", "Mark.lower",
    "Mark.necessary", "Mark.criterion", "Mark.normalCriterion", "Mark.bounded_iff", "Tags.strip",
    "Tags.unmark", "Tags.markedMatches", "Tags.junctions", "Tags.realize", "Tags.templates_iff",
    "Tags.criterion", "Tags.normalCriterion", "Tags.bounded_iff", "Fork.localColors",
    "Fork.schedule", "Fork.acyclic", "Fork.descent", "Fork.noGlobal", "Sink.attach_iff",
    "Sink.forget", "Sink.external", "Sink.pack", "Sink.unpack", "Sink.at_iff", "Sink.criterion",
    "Limit.used", "Limit.descent", "Limit.noLocal", "Example.middle_compatible",
    "Example.mark_matches", "Example.not_schedulable", "Example.schedulable",
    "Example.sites_acyclic", "Example.universal_descent", "Example.feasible_two",
    "Example.no_feasible_three",
)]
OFFSETS += ["TLCA12.Offset.Spectrum." + n for n in (
    "low", "high", "fromConv", "chain", "move", "abstractTest", "appTest", "properSub",
    "Stop.bound", "Stop.fit", "Stop.sub", "Stop.dummySub", "Stop.projSub", "Stop.select",
    "small", "read", "fits", "fitMix", "fitPack", "pick", "Stop.congr", "factor", "supply",
    "term", "edge", "reduce", "uniform", "closeLetters", "letters_iff", "extract", "machine",
    "single", "necessary", "representatives", "sumSub_left", "sumSub_right", "splitVar",
    "sumSub_fits", "sumSub_left_sub", "sumSub_right_sub", "sumSub_commute", "closedLocal",
    "closedOuter", "sumAction_seq_left", "sumAction_seq_right", "combine", "literal",
    "interpolation", "restore", "tagged", "realizeAll", "realize", "back", "uniform_iff",
    "templates_iff", "spectrum", "consistent", "sched", "append_iff", "separated", "noSchedule",
    "receive",
)]
OFFSETS += ["TLCA12.Offset.PairShape." + n for n in (
    "liftMove", "Move.step", "Move.square", "cycle", "fitsLast", "roots", "pickComm",
    "steps_add", "steps_conv", "step_comm", "steps_comm", "run", "actSteps", "steps_fit",
    "compare", "balance", "fromCounts", "two", "one", "count_append", "count_same", "count_zero",
    "difference", "single", "both", "extract", "forget", "ordered", "compatible", "unrestricted",
    "ordinary_iff", "one_iff", "two_iff", "any_iff", "criterion", "One.two", "Two.any",
    "ordinary", "fromOne", "size", "delay_one", "no_delay", "delay_iff", "smaller_network",
    "smaller", "Probe.positions", "Probe.normal", "Probe.reveal", "Probe.first", "Probe.clash",
    "Probe.reject", "Probe.blocked_iff", "Probe.absent", "Probe.inputFit", "Probe.typing",
    "Probe.raise", "Probe.larger", "Probe.residual", "Probe.finite", "Probe.detector",
    "Probe.paint", "Probe.signals", "Probe.wire", "Probe.listed", "Probe.cover", "Probe.supply",
    "Probe.accept", "Probe.literal_iff", "Probe.criterion", "Probe.uniform", "heights_iff",
    "endless", "small", "free_test", "commuting_test", "probe_any", "probe_two", "any_ordinary",
    "boundary", "two_ordinary", "one_ordinary", "one_boundary", "two_boundary", "free_boundary",
    "sharing", "universal_small",
)]
OFFSETS += ["TLCA12.Offset.WalkTest." + n for n in (
    "last", "extend", "changeEnd", "derivative", "principal", "listOne", "enumerate", "swap",
    "along", "after_eq", "representatives", "action", "table", "active", "feasible_iff",
    "rowFits", "rowSub", "rowType", "rowNormal", "getType", "getSub", "getNeutral", "getSteps",
    "readRow", "position", "marked", "sameProgram", "neutral", "normal", "covers", "clear_iff",
    "inpFit", "inputFit", "typing", "localType", "agree", "wire", "accept", "reveal", "expose",
    "reject", "fixed", "total", "avoid", "build", "criterion", "literal", "length_iff",
    "truncate", "short_iff", "length_test", "long_iff", "necessary", "transfer", "invariant",
    "sameWalks", "limit", "extendDivides", "size", "greatest", "extendEnd", "arrives_iff",
    "least", "reached", "leastSchedule", "schedule_iff", "full_iff", "longest", "common_iff",
    "colorFull", "forkNormal", "forkReject", "forkLiteral", "forkCounter", "obstruction",
    "colorFinite", "ordinary_full", "binary", "common_sharing", "allNecessary", "boundary",
)]
OFFSETS += ["TLCA12.Offset.CrossTest." + n for n in (
    "finite", "forward_iff", "undo_iff", "intersection", "initial", "final", "head", "tail",
    "suffix", "inWalk", "undo_one", "empty_mem", "make", "unchanged", "front", "clean", "funFit",
    "argFit", "inputFit", "getPort", "link", "leftType", "rightType", "typing", "accept",
    "leftRead", "rightRead", "observe", "transport", "simultaneous", "reject", "joint_iff",
    "target_iff", "fixed", "normal", "avoid", "build", "criterion", "literal", "support", "must",
    "shortEnds_iff", "both_iff", "schedule", "plainFeed", "impossible", "separate", "counter",
    "sharing", "testNormal", "shortLocal", "shortHeights", "families_iff", "uniformPairs",
    "obstruction", "boundary",
)]
OFFSETS += ["TLCA12.Offset.PairSplit." + n for n in (
    "Supplies.trans", "powerFit", "powerEq", "fits", "chain", "settle", "useAt", "ordinary",
    "times", "lower", "ordinary_iff", "endless_iff", "obstruction", "solution", "small",
    "boundary", "gap", "interval", "stable_iff", "le_time", "least", "timed_iff", "unbounded",
    "every", "count", "finite_iff", "sameTypes", "minimum", "Jump.shift", "one", "restrictPorts",
    "Jump.multiple", "common", "missing", "Between.jump", "finiteTypes", "badPort",
    "Advances.sub", "obstructionOne", "one_iff",
)]
OFFSETS += ["TLCA12.Offset.RayTest." + n for n in (
    "counts", "leCount", "residual", "needed", "letters_le", "short", "bounded", "schedule_iff",
    "Up.trans", "leastNat", "solved_iff", "core", "fits", "normal", "head", "ident", "typed",
    "add", "fixed", "program", "Acts.literal", "Acts.reject", "counter", "read", "Acts.ordinary",
    "Acts.iff", "merge", "combine", "noFork", "finiteForks", "policies_iff", "policies",
    "separation", "criterion", "normalTest", "Comb.finite", "Comb.pairs", "Comb.heights",
    "Comb.schedule", "Comb.policies", "Comb.everySelection", "Comb.gap", "gains_iff", "high_iff",
    "High.predecessor", "prefixGain", "gainPrefix", "ray_iff", "ray_test", "inScope", "range",
    "compress", "renNormal", "slot", "sparse", "pick", "Pick.lookup", "Pick.recover",
    "Pick.inflateOrder", "byUse", "Pick.inflateLiteral", "Pick.reflect", "Pick.support", "down",
    "finiteRoute", "finitePairs", "Small.few", "Small.mono", "reduced", "agreement_iff",
    "sparseOrder", "smallCounter", "sparseCriterion", "smallTest", "Comb.ordinary",
)]
OFFSETS += ["TLCA12.Offset.SpanTest." + n for n in (
    "fit", "extendFits", "subst", "introAll", "read", "atPosition", "atSelf", "term", "link",
    "one", "Through.apply", "perPort", "eliminateSupplier", "separate", "liftId", "allBound",
    "allFree", "arrows", "noDescent", "Example.fs", "Example.fr", "Example.commute",
    "Example.matchTypes", "Example.typing", "Example.split", "Example.noOrdinary",
    "Example.normal", "Example.one", "Example.needsBound", "Example.needsFree",
    "Example.blocked", "Tree.act_id", "Tree.act_act", "Tree.Closed.weaken", "Tree.closed_act",
    "Tree.positive", "Tree.monotone", "Tree.At.sub", "Tree.At.boundNodes", "Tree.At.strict",
    "Tree.At.join", "Tree.At.drop", "Tree.At.unique", "Tree.At.split", "Tree.run.add",
    "Tree.run.eq_act", "Tree.run.mul", "Tree.run.mono", "Tree.At.runBoth", "Tree.Comm.symm",
    "Tree.Comm.step", "Tree.Comm.run", "Tree.Comm.pow", "Tree.copies.add", "Tree.copies.long",
    "Tree.copies.decompose", "Tree.through", "Tree.recurring", "Tree.leastCost", "Tree.revisit",
    "Tree.marked", "Tree.descend", "Tree.meets", "Tree.aligned", "Tree.inheritEq",
    "Tree.afterLeft", "Tree.delay", "Tree.unequal", "Tree.view.grow", "Tree.view.rev",
    "Tree.Loc.make", "Tree.Loc.flip", "Tree.At.loc", "Tree.Loc.add", "Tree.Loc.drop",
    "Tree.Loc.trans", "Tree.Loc.refl", "Tree.Loc.symm", "Tree.Loc.neZero", "Tree.Loc.swap",
    "Tree.Bias.make", "Tree.Bias.pass", "Tree.view.left", "Tree.view.right", "Tree.Loc.turn",
    "Tree.times", "Tree.strictGrowth", "Tree.Loc.forward", "Tree.Loc.noReverse",
    "Tree.Loc.periodic", "Tree.Directed.pass", "Tree.Directed.unique", "Tree.Loc.oriented",
    "Tree.Loc.noOpposite", "Tree.Boundary.pass", "Tree.Loc.boundaries", "Tree.Loc.cuts",
    "Tree.Opened.pass", "Tree.Cut.bias", "Tree.Cut.excludes", "Tree.Cut.earlier",
    "Tree.Opened.inward", "Tree.Blank.pass", "Tree.chooseEq", "Tree.Eval.pass", "Tree.view.act",
    "Tree.scope", "Tree.Loc.scopeEq", "Tree.top.view", "Tree.Loc.topEq", "Tree.Blank.no",
    "Tree.Eval.matchChild", "Tree.Eval.agree", "Tree.Bad.opened", "Tree.Bad.pass",
    "Tree.Bad.leafBelow", "Tree.Bad.further", "Tree.Cut.self", "Tree.Lost.next",
    "Tree.Lost.Desc.trans", "Tree.Lost.Desc.cheaper", "Tree.Lost.impossible", "Tree.total",
    "Tree.evaluates", "Tree.Eval.eq", "Tree.Loc.values", "Tree.Eval.closed", "Tree.Bias.down",
    "Tree.Eval.onlyFree", "Tree.Eval.onlyBound", "Tree.advance.ok", "Tree.retreat.ok",
    "Tree.Cut.advanceAt", "Tree.Cut.retreatAt", "Tree.Eval.raise", "Tree.Eval.lower",
    "Tree.Eventually.map", "Tree.Eventually.both", "Tree.Eventually.each", "Tree.noCut",
    "Tree.noCuts", "Tree.distribute", "Tree.factor", "render.fits", "write.fits", "render.agree",
    "render.closed", "render.sub", "write.sub", "write.ren", "render.actTree", "write.actTree",
    "Covers.step", "atStar", "represents", "onto", "Reads.step", "Reads.back", "faithful",
    "varStar", "enumerate", "assign.star", "assign.ok", "spell", "Spells.apply", "commuteTrees",
    "asTrees", "kinds.bound", "slot.ok", "slot.keep", "fill.fits", "fill.outerVar",
    "fill.atSlot", "render.leavesEq", "support.mem", "implements", "extend.outerVar",
    "extend.weaken", "older.ok", "names.ok", "onOlder.ok", "onNewer.ok", "onNewer.fixes",
    "Fixes.weaken", "freeClosed", "boundClosed", "olderEffect", "newerEffect", "freeEq",
    "boundEq", "substitute", "zeroFactors", "zero", "constantWords", "again", "back", "three",
    "prefixCompatible", "transfer", "shortProbe", "fromProbe", "implication", "twoTests",
    "allSame", "sameWords", "optimal", "larger", "fitHigher", "Factors.higher",
    "firstOrderActions",
)]
OFFSETS += ["TLCA12.Offset.Pattern." + n for n in (
    "Shape.fold_congr", "Shape.All.fold", "Shape.through", "Expr.actCall", "Rules.single",
    "Rules.recover", "Rules.solve", "arity.bound", "apps.ok", "lambdas.ok", "apps.sub",
    "apps.conv", "lambdas.sub", "beta", "inst.outer", "inst.slot", "draw.ok", "draw.sub",
    "draw.fill", "code.ok", "code.beta", "env.ok", "put.ok", "name.ok", "name.sub", "put.square",
    "draw.depends", "code.fixed", "Rules.uses", "kindsOk", "Rules.fits", "Rules.applyHead",
    "Rules.sameSide", "Rules.commutes", "ty.ok", "Rules.compute", "Rules.shape", "Rules.one",
    "Turn.independent", "Turn.one", "Turn.impossible", "Turn.zero", "foldSub", "foldFits",
    "Rules.atName", "Rules.flatSide", "Rules.zero", "pad.atIndex", "pad.ok", "clip.ok",
    "clip.all", "Rules.fragment", "Rules.fragments", "Rules.first", "Graph.Down.times",
    "Graph.Link.times", "Graph.Safe.sameSign", "Graph.Safe.noPeriod", "Graph.Safe.unique",
    "Graph.Down.move", "Graph.Safe.back", "Graph.height.le", "Graph.height.lt",
    "Graph.Token.info", "Graph.Free.inside", "Graph.Link.back", "Graph.Link.next",
    "Graph.Link.cuts", "Graph.Link.free", "Graph.Safe.initial", "Graph.ForkAt.move",
    "Graph.ForkAt.matching", "Graph.ForkAt.down", "Graph.Eval.move", "Graph.Eval.unique",
    "Graph.Below.step", "Graph.mapAll", "Graph.Eval.leaves", "Graph.Bad.free", "Graph.Bad.next",
    "Graph.Bad.Later.trans", "Graph.Bad.cheaper", "Graph.Bad.absurd", "Graph.Safe.total",
    "Graph.Safe.table", "Graph.Table.equal", "Graph.Table.arrow", "Graph.Table.reaches",
    "Graph.Table.levels", "Graph.Table.flat", "Graph.Cut.sameSign", "Graph.Cut.later",
    "Graph.Cut.earlier", "Graph.ForkAt.shift", "Graph.ForkAt.raise", "Graph.Table.later",
    "Graph.Table.earlier", "Graph.Table.boundary", "Graph.Table.compare",
    "Graph.Table.Cross.sound", "Graph.Table.realize", "Graph.Safe.one", "Graph.Safe.zero",
    "Form.read.ok", "Form.mem", "Form.children", "Pairs.roots", "Pairs.children", "Pairs.expand",
    "Pairs.equivalent", "Pairs.literal", "Pairs.exposed", "Pairs.flip", "Pairs.hole",
    "Pairs.test", "Pairs.arrow", "Pairs.all", "Pairs.collect", "Pairs.Small.swap",
    "Pairs.Small.right", "Pairs.Small.linear", "Pairs.Small.leaves", "Pairs.Small.repeated",
    "Pairs.Small.realize", "Pairs.Small.triple", "Pairs.Small.leaf", "Pairs.Small.two",
    "Pairs.Small.little", "Pairs.lower", "Pairs.Unary.retains", "Pairs.Unary.comp",
    "Pairs.Unary.tall", "Pairs.Unary.smaller", "Pairs.Unary.inject", "Pairs.Unary.comparable",
    "Pairs.Unary.norm", "Pairs.Unary.forced", "Pairs.Unary.readPlug", "Pairs.Unary.enough",
    "Pairs.Unary.criterion", "Pairs.Unary.oneName", "Pairs.necessary", "Pairs.turns",
    "Pairs.minimum", "Pairs.Solvable.raise", "Graph.Below.trans", "Graph.Down.passes",
    "Graph.Safe.uniqueBranch", "Pairs.parts_count", "Pairs.cost_eq", "Pairs.unique",
    "Pairs.align", "Pairs.double_iff", "Pairs.twoArrows", "Graph.Model.left",
    "Graph.Model.right", "Graph.Model.link", "Graph.Model.down", "Graph.Model.aligned",
    "Graph.Solution.aligned", "Pairs.higher", "Pairs.zero", "Pairs.orderZeroBound",
    "Pairs.solutionAtOne", "Graph.Observe.arr", "Graph.Observe.conv", "Graph.Observe.swap",
    "Graph.Observe.powers", "Graph.Observe.fork", "Graph.Observe.chain", "Graph.Observe.rev",
    "Graph.Observe.link", "Graph.Observe.down", "Graph.Solution.safe", "Graph.Solution.raise",
    "Graph.criterion", "Pairs.criterion", "Pairs.collapse", "Pairs.strict", "Pairs.size",
    "Pairs.variable_iff",
)]
OFFSETS += ["TLCA12.Offset.Pattern." + n for n in (
    "Decision.Star.join", "Decision.Pivot.incoming", "Decision.Pivot.outgoing",
    "Decision.pivot_closed", "Decision.Closed.keep", "Decision.Elim.closed",
    "Decision.Elim.base", "Decision.Elim.le", "Decision.Step.down", "Decision.Step.before",
    "Decision.Step.after", "Decision.child", "Decision.descent", "Decision.elim_iff",
    "Decision.Price.either_iff", "Decision.Price.plus_iff", "Decision.Price.loop_iff",
    "Decision.weight.add", "Decision.weight.zero", "Decision.Best.congr", "Decision.Best.either",
    "Decision.Best.plus", "Decision.repeatTo", "Decision.Star.nonneg", "Decision.Best.loop",
    "Decision.Exact.update", "Decision.Exact.compute", "Decision.Tag.rank.le",
    "Decision.Tag.rank.merge", "Decision.Tag.rank.equal", "Decision.Tag.left",
    "Decision.Tag.right", "Decision.Tag.rev", "Decision.Tag.add", "Decision.Tag.found",
    "Decision.Tag.Sound.le", "Decision.Tag.Sound.merge", "Decision.Tag.Sound.neg",
    "Decision.Tag.Sound.plus", "Decision.Tag.Sound.collect", "Decision.grid.mem",
    "Decision.size.bound", "Decision.size.gain", "Decision.unstable", "Decision.stable",
    "Decision.store.eq", "Decision.Input.closed", "Decision.Input.rounds_eq",
    "Decision.Input.saved_eq", "Decision.Input.base_sound", "Decision.Input.Sound.descend",
    "Decision.Input.Sound.more", "Decision.Input.link_sound", "Decision.Input.covers",
    "Decision.Period.can_repeat", "Decision.Period.unlimited", "Decision.Input.link_best",
    "Decision.Best.collect", "Decision.Input.first", "Decision.Input.stages_eq",
    "Decision.Input.allWalks", "Decision.Best.present", "Decision.Best.low", "Decision.safe_iff",
    "Decision.aligned_iff", "Decision.Input.minus", "Decision.Input.plus", "Decision.Input.both",
    "Decision.Input.flip_iff", "Decision.Input.all_iff", "Decision.Input.zeroFree",
    "Decision.Input.signs", "Decision.Input.correct", "Pairs.inParts", "Pairs.full",
    "Pairs.input_graph", "Pairs.check_iff", "Pairs.judgement", "Decision.Tag.Bounded.up",
    "Decision.Tag.Bounded.merge", "Decision.Tag.Bounded.neg", "Decision.Tag.Bounded.plus",
    "Decision.Tag.Bounded.collect", "Decision.Input.baseBound", "Decision.Input.descendBound",
    "Decision.Input.nextBound", "Decision.Input.roundBound", "Decision.Input.linkBound",
    "Decision.Price.Bounded.up", "Decision.Price.Bounded.either", "Decision.Price.Bounded.plus",
    "Decision.Price.Bounded.loop", "Decision.Price.Bounded.collect",
    "Decision.Tag.Bounded.price", "Decision.costUpdate", "Decision.costCompute",
    "Decision.Input.firstBound", "Decision.Input.limitBound", "Decision.Input.side_eq",
    "Decision.Input.thresholds", "Decision.Input.magnitude", "Decision.Input.minimum",
)]
OFFSETS += ["TLCA12.Offset.Pattern.Parameter." + n for n in (
    "blank_eval", "plug", "Rule.move", "Rule.zeros", "Rule.under", "Rule.fundamental",
    "eval_iterate", "eval_walk", "iter_add", "iter_ap", "walk_ap", "commute_iter", "walk_walk",
    "Good.const", "Good.succ", "inheritGood", "testVar", "testSelf", "capacityHead", "capacity",
    "Jump.times", "Jump.unique", "Represent.ne_zero", "Represent.same", "slots_length",
    "slots_all", "count_le", "represent", "unit_bound", "Delay.chain", "Delay.split",
    "Delay.gain", "arrows_count", "unwrap", "lower", "from_use", "lower_use", "equations_iff",
    "usage_iff", "Equations.use", "family_lower", "usage_lower", "family_nonempty",
    "usage_nonempty", "reads", "wrap", "of_cycle", "cycle_run", "ground_cycle", "ground_family",
    "sharp_low", "sharp_low_use", "binary_inj", "position_lt", "position_inj", "address_inj",
    "reverseTest", "testApply", "testWeaken", "point_ok", "point_conv", "bank_low", "bit_sub",
    "bit_ok", "get_sub", "get_ok", "get_conv", "build_ok", "build_sub", "build_conv", "get_build",
    "maxArgs_le", "shape", "Pad.exists", "blank_sub", "blank_ok", "header_low",
    "Layout.at_address", "Layout.read_ok", "Layout.write_ok", "Layout.read_sub",
    "Layout.write_sub", "Layout.project", "Layout.compare", "packed_bound", "Layout.encode_ok",
    "Layout.send_ok", "Layout.simulate", "Layout.commutes", "read_sub", "Equations.raise",
    "Equations.pack", "room", "one_parameter", "small_header", "binary_family", "sharp_high",
    "sharp_high_use", "minimum_use", "Compact.part_sub", "Compact.part_ok", "Compact.select_part",
    "Compact.carry_ok", "Compact.carry_part", "Compact.tree_ok", "Compact.tree_sub",
    "Compact.tree_open", "Compact.tree_split", "Compact.tree_test", "Compact.fill_ok",
    "Compact.fill_sub", "Compact.sections", "Compact.read_left", "Compact.read_right",
    "Compact.correct", "Compact.reg_ok", "Compact.tick_ok", "Compact.code_ok",
    "Compact.header_size", "Compact.size_ren", "Compact.part_size", "Compact.tree_size",
    "Compact.point_size", "Compact.select_size", "Compact.carry_size", "Compact.fill_size",
    "Compact.tick_size", "Compact.context_size", "Compact.written_context",
    "Compact.budget_lower", "Compact.sum_bound", "Compact.data_bound", "Compact.read_size",
    "Compact.input_size", "Compact.output_size", "Compact.tick_three", "Compact.short_derivation",
    "Compact.small", "Compact.data_poly", "Compact.total_poly", "Compact.size_gap", "skeleton_ok",
    "read_skeleton", "vacant", "id_commutes", "Equations.echoed", "close_echo", "empty_iff",
    "Minimum.unique", "Minimum.zero", "Minimum.one", "no_width", "width_iff", "prefix_height",
    "smaller", "usage_empty", "bare", "no_useWidth", "transfer", "useWidth_iff",
    "Compact.normal_tree", "Compact.normal_fill", "Compact.normal_read", "Compact.expanded",
    "Compact.binary_counter", "Delay.take", "walk_arr", "subtrees", "reflects", "no_merge",
    "diagonal_bound", "input_bound", "normal_input", "Fixed.forget", "Fixed.raise", "Fixed.use",
    "FixedUse.exposed", "Fixed.pack", "fixed_cycle", "fixed_binary", "fixed_minimum",
    "Parity.base_link", "Parity.under", "Parity.observe_link", "Parity.orbit_link",
    "Parity.reads", "Parity.flat_size", "Parity.table_size", "Parity.table_all",
    "Parity.finite_model", "Parity.finite_states", "Parity.collide", "Parity.period",
    "Parity.ReturnAt.later", "Parity.ReturnAt.multiple", "Parity.ReturnAt.row",
    "Parity.odd_multiple", "Parity.long_period", "Parity.cap", "Parity.finite_delay",
    "Arity.eta_ok", "Arity.eta_sub", "Arity.eta_ren", "Arity.eta_conv", "Arity.eta_ap",
    "Arity.twice", "Arity.long_ok", "Arity.long_ren", "Arity.long_congr", "Arity.long_fixed",
    "Arity.long_sub_aux", "Arity.long_sub", "Arity.ext_conv", "Arity.Ext.refl", "Arity.Ext.symm",
    "Arity.Ext.trans", "Arity.Ext.ap", "Arity.Ext.arr", "Arity.Ext.sub", "Arity.Ext.subst",
    "Arity.Ext.ren", "Arity.Ext.abs", "Arity.Ext.lam", "Arity.Ext.beta", "Arity.only_ok",
    "Arity.only_sub", "Arity.only_ext", "Arity.only_self", "Arity.expand_ok", "Arity.long_read",
    "Arity.strict_commutes", "Arity.strict_solution", "Arity.singleton_solution",
    "Arity.action_equal", "Arity.Op.ext", "Arity.Op.ren", "Arity.Op.call", "Arity.blank_fits",
    "Arity.Retract.simulate", "Arity.Retract.preserve", "Arity.Retract.transport",
    "Arity.U_order", "Arity.U_allowed", "Arity.ground", "Arity.universal_one", "Arity.universal",
    "Arity.wk2_give", "Arity.wk3_give", "Arity.beta2", "Arity.beta3", "Arity.ext2", "Arity.ext3",
    "Arity.app2_ext", "Arity.app3_ext", "Arity.lam2_ok", "Arity.lam3_ok", "Arity.choose_left",
    "Arity.choose_right", "Arity.bit_fits", "Arity.bit_ren", "Arity.wk2_op", "Arity.wk3_op",
    "Arity.Tag.initial_value", "Arity.Tag.query", "Arity.tags", "Arity.choose_ok",
    "Arity.choose_ext", "Arity.choose_value", "Arity.Tag.store_ok", "Arity.Tag.store_sub",
    "Arity.Tag.store_ext", "Arity.choose_sub", "Arity.Tag.test_store", "Arity.Tag.store_ren",
    "Arity.Tag.extract", "Arity.table", "Arity.Table.read_ok", "Arity.Table.phase_ok",
    "Arity.Table.first_ok", "Arity.Table.second_ok", "Arity.Table.advance",
    "Arity.Table.sub_action", "Arity.Table.left_step", "Arity.Table.right_step",
    "Arity.Table.phase_swap", "Arity.Table.commute", "Arity.Table.extend_ok", "Arity.Table.meet",
    "Arity.Table.finish", "Arity.Table.wrapper", "Arity.Table.double", "Arity.Possible.raise",
    "Arity.canonical", "Arity.zero_depth", "Arity.use_iff", "Arity.sq_sub", "Arity.Depth.prev",
    "Arity.Depth.down", "Arity.Depth.cap", "Arity.Depth.base", "Arity.Depth.next",
    "Arity.threshold", "Arity.strictly_increasing", "Arity.strict_order", "Arity.fixed_solution",
    "Arity.Retract.fixed", "Arity.Table.half", "Arity.Table.half_wrap",
    "Arity.Table.fixed_double", "Arity.Solo.forget", "Arity.solo_zero", "Arity.solo_iff",
    "Arity.Solo.prev", "Arity.Solo.down", "Arity.Solo.next", "Arity.solo_threshold",
    "Arity.solo_increasing", "Arity.solo_strict", "distinct_input", "Arity.solo_example",
    "Raw.Known.member", "Raw.Known.conv", "Raw.Known.arr", "Raw.Known.link", "Raw.Known.follow",
    "Raw.Link.known", "Raw.Link.ap", "Raw.Forest.root", "Raw.Forest.arr", "Raw.single",
    "Raw.known_zero", "Raw.known_all", "Raw.Ready.conv", "Raw.read_neutral", "Raw.Inputs.extend",
    "Raw.iter_sub", "Raw.walk_sub", "Raw.Inputs.link", "Raw.test_refl", "Raw.zero_link",
    "Raw.id_inputs", "Raw.Args.conv", "Raw.Args.zero", "Raw.Args.Match.link",
    "Raw.Args.Match.ready", "Raw.leaves_cost", "Raw.Quota.var", "Raw.Quota.all", "Raw.Quota.arr",
    "Raw.Quota.ap", "Raw.Quota.push", "Raw.Quota.lam", "Raw.quota", "Raw.forest", "Raw.price",
    "Raw.fixed_price", "Raw.moved_price", "Raw.leaves_pos", "Raw.kind_pos", "Raw.binary",
    "Raw.tight", "Raw.right_extra", "Raw.right_fit", "Raw.left_cost", "Raw.right_cost",
    "Raw.left_size", "Raw.right_size", "Raw.short_wrap", "Raw.stride", "Raw.actual", "Raw.lower",
    "Raw.sharp", "Raw.last", "Raw.cost_lower", "Raw.cubic", "Raw.gap", "Linear.sum_sub",
    "Linear.next_sub", "Linear.sum_ok", "Linear.next_ok", "Linear.bit_case", "Linear.sum_value",
    "Linear.next_value", "Linear.advance_ok", "Linear.digit_sub", "Linear.advance_sub",
    "Linear.digit_conv", "Linear.advance_conv", "Linear.digit_beta", "Linear.advance_part",
    "Linear.idle", "Linear.next_tree", "Linear.correct", "Linear.shift_ok", "Linear.shift_three",
    "Linear.input_ok", "Linear.sum_size", "Linear.next_size", "Linear.digit_size",
    "Linear.advance_size", "Linear.shift_size", "Linear.data_size", "Linear.initial_size",
    "Linear.proof_size", "Linear.BinaryCost.forget", "Linear.data_poly", "Linear.total_poly",
    "Linear.quadratic", "Linear.separation", "Linear.unique", "Linear.no_wait",
    "Linear.sensitive", "Linear.arity_size", "Linear.ports_size", "Linear.Controls.lift",
    "Linear.charge", "Linear.hole_size", "Linear.lots", "Linear.shift_left", "Linear.shift_right",
    "Linear.cost", "Linear.reg_args", "Linear.binary_lower", "Linear.binary_rate",
    "Charge.home_length", "Charge.identity", "Charge.Allowed.inputs", "Charge.Allowed.high",
    "Charge.Allowed.extend", "Charge.extra_le", "Charge.extra_low", "Charge.Fees.low",
    "Charge.Fees.var", "Charge.Fees.high", "Charge.Fees.all", "Charge.Fees.arr", "Charge.Fees.ap",
    "Charge.Fees.push", "Charge.Fees.lam", "Charge.fees", "Charge.priced_forest",
    "Charge.distinct", "Charge.tariff", "Charge.fixed_tariff", "Charge.moved_tariff",
    "Charge.kind_order", "Charge.header_at", "Charge.wider", "Charge.short_zero", "Charge.active",
    "Charge.column", "Charge.image_floor", "Charge.data", "Charge.final_line",
    "Charge.ground_header", "Charge.Bill.use", "Charge.floor", "Charge.penalty", "Charge.optimum",
    "Charge.cost_lower", "Charge.packed_cost", "Charge.name_cost", "Charge.end_cost",
    "Charge.ground_cost", "Charge.wheel", "Charge.exact_bill", "Charge.minimum",
    "Charge.line_pos", "Charge.only_var", "Charge.tight_bill", "Charge.Bare.down",
    "Charge.Bare.wrap", "Charge.Bare.middle", "Charge.Bare.sum", "Charge.Bare.min",
    "Charge.Bare.flat", "Charge.Bare.single", "Charge.separates", "Charge.no_repeat",
    "Charge.fills_list", "Charge.one_symbol", "Charge.orbit_perm", "Charge.home_unit",
    "Charge.orbit_unit", "Charge.sum_same", "Charge.ground_size", "Charge.orbit_cost",
    "Charge.all_ground", "Charge.Cycle.width", "Charge.Cycle.wrap", "Charge.Cycle.middle",
    "Charge.Cycle.attains", "Charge.rigidity", "Charge.assemble", "Charge.canonical",
    "Linear.raise_written", "Linear.BinaryCost.both", "Linear.Both.lower", "Linear.upper",
    "Linear.rates", "Linear.sharp_gap", "Third.Sound.raise", "Third.plain_sound",
    "Third.plain_basic", "Third.free_sound", "Third.Fits.raise", "Third.Fits.link",
    "Third.Fits.extend", "Third.Accepts.extend", "Third.Calls.Valid.raise",
    "Third.Calls.Match.link", "Third.Calls.Match.ready", "Third.Calls.ofArgs_valid",
    "Third.Calls.ofArgs_match", "Third.Funds.raise", "Third.Funds.var", "Third.Funds.all",
    "Third.Funds.arr", "Third.Funds.pop", "Third.Funds.lam", "Third.Funds.low",
    "Third.Funds.high", "Third.positive", "Third.major", "Third.CoversCost.supply",
    "Third.CoversCost.ap", "Third.cover", "Third.dictionary", "Third.cancel",
    "Third.weight_shift", "Third.weight_fixed", "Third.weight_hole", "Third.from_weight",
    "Third.size_shift", "Third.each", "Third.filling", "Third.endpoints", "Third.bill",
    "Third.overhead", "Third.lower", "Third.growth", "Reuse.Split.add", "Reuse.Split.mul",
    "Reuse.factor", "Reuse.prod_le", "Reuse.part_price", "Reuse.scaled", "Reuse.price",
    "Reuse.tax", "Reuse.hole", "Reuse.Cap.forget", "Reuse.lower", "Reuse.unit",
    "Reuse.distribution", "Reuse.allocation", "Reuse.density", "Reuse.uses_ren",
    "Reuse.uses_part", "Reuse.spread_sub", "Reuse.spread_size", "Reuse.spread_ok",
    "Reuse.spread_zero", "Reuse.spread_conv", "Reuse.spread_tree", "Reuse.base",
    "Reuse.branch_sub", "Reuse.opened", "Reuse.reg_ok_bound", "Reuse.prepare", "Reuse.emit_ok",
    "Reuse.emit_sub", "Reuse.emit_size", "Reuse.emit_conv", "Reuse.emit_uses", "Reuse.more",
    "Reuse.blocks", "Reuse.describe", "Reuse.congr_read", "Reuse.enough", "Reuse.needed",
    "Reuse.fillings", "Reuse.charge", "Reuse.witness", "Reuse.Cap.raise", "Reuse.upper",
    "Reuse.log_upper", "Reuse.log_lower", "Reuse.exponents", "Reuse.log_cost", "Reuse.necessary",
    "Reuse.budget_le", "Reuse.sufficient", "Reuse.polynomial", "Reuse.square", "Reuse.dominate",
    "Reuse.margin", "Reuse.strict", "Reuse.member", "Reuse.least", "Reuse.required",
    "Reuse.attainable", "Reuse.criterion", "Reuse.Feasible.raise", "Reuse.sum_next",
    "Reuse.pooled_down", "Reuse.sum_lower", "Reuse.sum_upper", "Reuse.sum_zero",
    "Reuse.total_necessary", "Reuse.choose", "Reuse.total_sufficient", "Reuse.pooled_polynomial",
    "Reuse.step", "Reuse.affine", "Reuse.peak", "Reuse.frontier", "Reuse.slope_lower",
    "Reuse.slope_gap", "Reuse.slope_upper", "Reuse.pooling", "Motion.branch_test",
    "Motion.branch_ok", "Motion.branch_size", "Motion.last_sub", "Motion.last_part",
    "Motion.last_test", "Motion.last_ok", "Motion.last_size", "Motion.sat_sub", "Motion.sat_test",
    "Motion.sat_conv", "Motion.sat_ok", "Motion.sat_size", "Motion.sat_square",
    "Motion.Bundle.refl", "Motion.Bundle.symm", "Motion.Bundle.trans", "Motion.Bundle.stable",
    "Motion.Bundle.raise", "Motion.strip_nodes", "Motion.fork_sub", "Motion.fork_near",
    "Motion.fork_ok", "Motion.fork_size", "Motion.pair_eq", "Motion.finish_sub",
    "Motion.drop_sub", "Motion.finish_near", "Motion.drop_near", "Motion.peel_sub",
    "Motion.peel_near", "Motion.rest_nodes", "Motion.comb_sub", "Motion.comb_near",
    "Motion.delay_sub", "Motion.delay_near", "Motion.rim_sub", "Motion.rim_near",
    "Motion.rim_last", "Motion.view_sub", "Motion.view_near", "Motion.along", "Motion.view_delay",
    "Motion.initial_sub", "Motion.initial_left", "Motion.initial_rim", "Motion.initial_view",
    "Motion.right_rim", "Motion.right_view", "Motion.layer_ge", "Motion.finish_price",
    "Motion.drop_price", "Motion.delay_price", "Motion.peel_price", "Motion.reading_ge",
    "Motion.comb_cost", "Motion.rim_price", "Motion.view_price", "Motion.Stage.front_ok",
    "Motion.Stage.end_ok", "Motion.Stage.panel_nodes", "Motion.Stage.offer_ok",
    "Motion.Stage.offer_square", "Motion.Stage.active", "Motion.Stage.live_edge",
    "Motion.Stage.edge", "Motion.Stage.next_flow", "Motion.Stage.terminal_face",
    "Motion.Stage.terminal_flow", "Motion.Stage.terminal_ok", "Motion.args_reg",
    "Motion.mass_env", "Motion.Machine.comm", "Motion.imageCost_ends", "Motion.imageCost_layer",
    "Motion.name_size", "Motion.put_price", "Motion.start", "Motion.Bundle.length",
    "Motion.Bundle.prior", "Motion.Bundle.prior_sub", "Motion.Bundle.prior_vals",
    "Motion.Bundle.lookup", "Motion.Bundle.fits_ren", "Motion.Bundle.vars_fits",
    "Motion.Bundle.over_all", "Motion.Bundle.close_near", "Motion.Bundle.load_ok",
    "Motion.Bundle.close_price", "Motion.Bundle.load_price", "Motion.Bundle.over_sub",
    "Motion.Bundle.load_square", "Motion.Bundle.enlarge_square", "Motion.Bundle.extend",
    "Motion.Bundle.weakened", "Motion.Bundle.images", "Motion.Bundle.table_nodes",
    "Motion.Bundle.collect_ok", "Motion.Bundle.take_ok", "Motion.Bundle.collect_sub",
    "Motion.Bundle.collect_near", "Motion.Bundle.take_collected", "Motion.Bundle.mass_over",
    "Motion.Bundle.weight_table", "Motion.Bundle.weight_strip", "Motion.Bundle.weight_rest",
    "Motion.Bundle.weight_panel", "Motion.sub_after", "Motion.after_zero", "Motion.after_succ",
    "Motion.Stops.later", "Motion.after_id", "Motion.Bundle.load_sub", "Motion.Bundle.over_iter",
    "Motion.Bundle.enlarge_after", "Motion.Bundle.enlarge_stops", "Motion.Bundle.enlarge_price",
    "Motion.Bundle.close_collect", "Motion.Bundle.located", "Motion.Bundle.follows",
    "Motion.Bundle.many", "Motion.front_low", "Motion.side_low", "Motion.side_step",
    "Motion.front_power", "Motion.side_power", "Motion.Stage.bundle_id",
    "Motion.Stage.front_base", "Motion.Stage.stationary", "Motion.Stage.Paced.ends",
    "Motion.Stage.offer_front", "Motion.Stage.offer_total", "Motion.Stage.previous_paced",
    "Motion.Stage.previous", "Motion.Stage.mass_step", "Motion.Stage.build",
    "Motion.Stage.begin_flow", "Motion.Light.raise", "Motion.Light.pair", "Motion.added",
    "Motion.added_ok", "Motion.at_zero", "Motion.halve", "Motion.short", "Motion.Stage.route",
    "Motion.construction", "Motion.MaxImage.lift", "Motion.join_le", "Motion.spend",
    "Motion.column_charge", "Motion.header_total", "Motion.Within.raise", "Motion.paid",
    "Motion.charged", "Motion.width", "Motion.costs", "Motion.fill_price", "Motion.total",
    "Motion.realize", "Motion.divide", "Motion.allow", "Motion.polynomial", "Motion.threshold",
    "Motion.expanded_iff", "Motion.written_iff", "Sight.Agree.low", "Sight.Agree.exactness",
    "Sight.Agree.trans", "Sight.Agree.sub", "Sight.Agree.test", "Sight.Agree.ap",
    "Sight.Agree.lam", "Sight.Same.lift", "Sight.Same.all", "Sight.Same.observe",
    "Sight.head_shape", "Sight.head_inj", "Sight.Observe.lift", "Sight.Observe.low",
    "Sight.fresh_sub", "Sight.fresh_open", "Sight.Check.agree", "Sight.Agree.check",
    "Sight.Observe.check", "Sight.characterize", "Sight.characterize_all", "Sight.outer_sub",
    "Sight.outer_ok", "Sight.outer_ap", "Sight.outer_test", "Sight.expand_ok", "Sight.Rigid.step",
    "Sight.Rigid.steps", "Sight.Rigid.no_lam", "Sight.High.agree", "Sight.necessary",
    "Sight.Good.same", "Sight.expansion", "Sight.exact_rule", "Sight.exact_unbounded",
    "Packing.weight_perm", "Packing.weight_append", "Packing.extract", "Packing.divides",
    "Packing.multiple", "Packing.fits", "Packing.bins", "Packing.positive", "Packing.each_le",
    "Packing.each_lt", "Packing.Prefix.capacity", "Packing.Prefix.singleton",
    "Packing.Prefix.represent", "Packing.Prefix.exact_capacity", "Packing.choice_sub",
    "Packing.choice_ok", "Packing.choice_conv", "Packing.Prefix.write_ok",
    "Packing.Prefix.write_sub", "Packing.Prefix.compare", "Packing.Access.exists_of_mem",
    "Packing.high_reg", "Packing.membership", "Packing.Registers.good", "Packing.Registers.low",
    "Packing.slot_weight", "Packing.table_iff", "Packing.Table.encode_ok",
    "Packing.Table.fill_ok", "Packing.Table.send_ok", "Packing.Table.recover",
    "Packing.Table.reflect", "Packing.Table.simulate", "Packing.apply_cons",
    "Packing.RankedWord.ok", "Packing.Table.simulate_word", "Packing.Table.word_iff",
    "Packing.Table.positive_images", "Packing.Table.positive_iff", "Packing.Table.two",
    "Packing.Table.commute_iff", "Packing.Table.square", "Packing.Table.commutes",
    "Packing.Table.compare", "Packing.Table.pattern", "Packing.product_ok", "Packing.single",
    "Packing.double", "Packing.Table.faithful", "Packing.Table.multiply", "Packing.Table.unit",
    "Packing.Table.nonempty", "Packing.Example.regs", "Packing.Example.collapse_ok",
    "Packing.Example.expand_ok", "Packing.Example.weak", "Packing.Example.distinct",
    "Packing.Example.strict", "Packing.blank_size", "Packing.Prefix.write_size",
    "Packing.Table.encoding", "Packing.Table.entry", "Packing.Table.entire", "Packing.at_one",
    "Packing.Table.recode", "Packing.Table.filling", "Packing.pack", "Packing.image_bound",
    "Packing.total_bound", "Packing.priced", "Packing.seed", "Packing.first", "Packing.together",
)]
PARAMETER_FILES = (
    "ParameterRelation", "ParameterPowers", "ParameterProfile", "ParameterCapacity",
    "ParameterDiagonal", "ParameterCount", "ParameterDelay", "ParameterFamily", "ParameterCycle",
    "ParameterBit", "ParameterBank", "ParameterPad", "ParameterLayout", "ParameterPack",
    "ParameterSharp", "ParameterCarry", "ParameterTree", "ParameterCode", "ParameterSize",
    "ParameterBill", "ParameterSmall", "ParameterEmpty", "ParameterDecision", "ParameterVariable",
    "ParameterDetermine", "ParameterExpand", "ParameterSubtrees", "ParameterDistinct",
    "ParameterFixed", "ParameterParity", "ParameterStates", "ParameterPeriod", "ParameterLimit",
    "ParameterEta", "ParameterLong", "ParameterExt", "ParameterStrict", "ParameterRetract",
    "ParameterEmbed", "ParameterUniversal", "ParameterTriple", "ParameterCalls", "ParameterTag",
    "ParameterTagStep", "ParameterTable", "ParameterCells", "ParameterPhase", "ParameterDouble",
    "ParameterDepth", "ParameterHierarchy", "ParameterHalf", "ParameterSolo", "ParameterWitness",
    "ParameterReference", "ParameterForest", "ParameterDefault", "ParameterStack",
    "ParameterQuota", "ParameterBound", "ParameterPrice", "ParameterSymbols", "ParameterAttain",
    "ParameterExact", "ParameterUnshared", "ParameterDigits", "ParameterIncrement",
    "ParameterCountUp", "ParameterLength", "ParameterQuadratic", "ParameterSensitive",
    "ParameterArityCost", "ParameterWide", "ParameterFees", "ParameterRates", "ParameterCompose",
    "ParameterPriceTree", "ParameterTariff", "ParameterHeader", "ParameterOutlay",
    "ParameterTally", "ParameterRibbon", "ParameterWheel", "ParameterEquality", "ParameterBare",
    "ParameterFlat", "ParameterPermutation", "ParameterOrbit", "ParameterRigidity",
    "ParameterCanon", "ParameterPolicies", "ParameterFamilyCost", "ParameterEnvironments",
    "ParameterDemand", "ParameterFunds", "ParameterBind", "ParameterArithmetic",
    "ParameterProduct", "ParameterPerHole", "ParameterSquares", "ParameterGrowth",
    "ParameterFactor", "ParameterScale", "ParameterResponse", "ParameterDistribution",
    "ParameterDensity", "ParameterUnroll", "ParameterAbbreviate", "ParameterChunk",
    "ParameterFiller", "ParameterBlockCost", "ParameterThreshold", "ParameterRate",
    "ParameterPolicy", "ParameterPool", "ParameterPooledCost", "ParameterStep",
    "ParameterPooling", "ParameterLast", "ParameterSaturate", "ParameterBundle", "ParameterStrip",
    "ParameterStripMap", "ParameterEnds", "ParameterRim", "ParameterViews", "ParameterViewsCarry",
    "ParameterRowPrice", "ParameterReadPrice", "ParameterPhases", "ParameterNext",
    "ParameterEdge", "ParameterFinalRow", "ParameterMachine", "ParameterStart", "ParameterSlots",
    "ParameterAssign", "ParameterOpenSquare", "ParameterReadBack", "ParameterFamilies",
    "ParameterMass", "ParameterMoment", "ParameterAdvance", "ParameterTimeline",
    "ParameterDuration", "ParameterAllocate", "ParameterPace", "ParameterPlayback",
    "ParameterTrip", "ParameterClock", "ParameterComb", "ParameterHalve", "ParameterAcross",
    "ParameterActionPrice", "ParameterChargeBoth", "ParameterQuintic", "ParameterFreedom",
    "ParameterExpanded", "ParameterSight", "ParameterInstances", "ParameterProbe",
    "ParameterExamine", "ParameterCharacterize", "ParameterOuter", "ParameterRigid",
    "ParameterSuffix", "ParameterPartitions", "ParameterBins", "ParameterPrefix",
    "ParameterDispatch", "ParameterAccess", "ParameterPrefixMap", "ParameterSimulate",
    "ParameterWords", "ParameterPositive", "ParameterSimultaneous", "ParameterLocalUnit",
    "ParameterStrictTest", "ParameterTreeBill", "ParameterRecode", "ParameterSingleCosts",
    "ParameterTogether",
)
DECISION_FILES = (
    "DecisionPivot", "DecisionDescent", "DecisionPrice", "DecisionLoop", "DecisionTag",
    "DecisionWitness", "DecisionStop", "DecisionSeed", "DecisionCache", "DecisionAllLinks",
    "DecisionLinkPrice", "DecisionOneStep", "DecisionObserve", "DecisionTest", "DecisionForms",
    "DecisionTagBound", "DecisionPriceBound", "DecisionBounds",
)
PATTERN_FILES = (
    "PatternShape", "PatternExpr", "PatternBuild", "PatternCheck", "PatternApply", "PatternBeta",
    "PatternDraw", "PatternCode", "PatternNames", "PatternFixed", "PatternOperators",
    "PatternCompute", "PatternLayer", "PatternTurn", "PatternFlat", "PatternClip",
    "PatternFragment", "PatternGraph", "PatternSolution", "PatternSigns", "PatternReach",
    "PatternToken", "PatternBound", "PatternEval", "PatternUnique", "PatternTotal",
    "PatternTable", "PatternShift", "PatternCross", "PatternCompare", "PatternSupport",
    "PatternSufficient", "PatternForm", "PatternPairs", "PatternTest", "PatternCollect",
    "PatternSmall", "PatternRepeat", "PatternSize", "PatternUnary", "PatternUniform",
    "PatternUniformIff", "PatternMinimum", "PatternMono", "PatternFew", "PatternCost",
    "PatternAligned", "PatternAlignedZero", "PatternExistence", "PatternNecessarySafe",
    "PatternCriterion",
)
SPAN_TEST_FILES = (
    "SpanTestPrefix", "SpanTestRead", "SpanTestLocal", "SpanTestFactor", "SpanTestSplit",
    "SpanTestRigid", "SpanTestExample", "SpanTestTwoBlocks", "SpanTestTree", "SpanTestAddress",
    "SpanTestIter", "SpanTestReach", "SpanTestVisit", "SpanTestRecur", "SpanTestPower",
    "SpanTestWindow", "SpanTestLocation", "SpanTestBalance", "SpanTestDirection",
    "SpanTestPeriod", "SpanTestCut", "SpanTestEvaluate", "SpanTestHeads", "SpanTestAgree",
    "SpanTestFailure", "SpanTestDescent", "SpanTestTotal", "SpanTestPure", "SpanTestActions",
    "SpanTestShift", "SpanTestLimit", "SpanTestTreeFactor", "SpanTestRender", "SpanTestNatural",
    "SpanTestSource", "SpanTestFaithful", "SpanTestAlphabet", "SpanTestSpell", "SpanTestSlots",
    "SpanTestSupport", "SpanTestBlocks", "SpanTestImplement", "SpanTestZero", "SpanTestClasses",
    "SpanTestImplication", "SpanTestTests", "SpanTestMinimum", "SpanTestLocalOrder",
)
RAY_TEST_FILES = (
    "RayTestCount", "RayTestHeight", "RayTestSchedule", "RayTestLocal", "RayTestCore",
    "RayTestTerm", "RayTestAction", "RayTestSelect", "RayTestOrdinary", "RayTestMerge",
    "RayTestMax", "RayTestFork", "RayTestCriterion", "RayTestComb", "RayTestTurn", "RayTestGain",
    "RayTestRay", "RayTestMention", "RayTestTrim", "RayTestReindex", "RayTestReduce",
    "RayTestSparse",
)
PAIR_SPLIT_FILES = (
    "PairSplitOrbit", "PairSplitRead", "PairSplitClock", "PairSplitStable", "PairSplitPath",
    "PairSplitDelay", "PairSplitBoundary", "PairSplitChange", "PairSplitLevels",
    "PairSplitCount", "PairSplitFinite", "PairSplitLimit", "PairSplitMinimum", "PairSplitSkip",
    "PairSplitPorts", "PairSplitSynchronize", "PairSplitBetween", "PairSplitEnds",
)
CROSS_TEST_FILES = (
    "CrossTestMix", "CrossTestIndex", "CrossTestTable", "CrossTestProgram", "CrossTestTypes",
    "CrossTestAccept", "CrossTestObserve", "CrossTestCut", "CrossTestReject",
    "CrossTestCriterion", "CrossTestSupport", "CrossTestBounds", "CrossTestHelly",
    "CrossTestPlain", "CrossTestRefute", "CrossTestSharing", "CrossTestHeight", "CrossTestMany",
    "CrossTestBoundary",
)
WALK_TEST_FILES = (
    "WalkTestLast", "WalkTestStates", "WalkTestRange", "WalkTestAction", "WalkTestTable",
    "WalkTestLive", "WalkTestRows", "WalkTestProgram", "WalkTestShape", "WalkTestTyping",
    "WalkTestAccept", "WalkTestCut", "WalkTestReject", "WalkTestCriterion", "WalkTestLength",
    "WalkTestTransfer", "WalkTestLimit", "WalkTestMeet", "WalkTestSchedule",
    "WalkTestUnbranched", "WalkTestFork", "WalkTestForkTyping", "WalkTestBinary",
    "WalkTestBoundary",
)
PAIR_SHAPE_FILES = (
    "PairShapeLift", "PairShapeCycle", "PairShapeCount", "PairShapeBalance", "PairShapeRealize",
    "PairShapeDetect", "PairShapeExtract", "PairShapeFree", "PairShapeCriterion",
    "PairShapeChain", "PairShapeMinimum", "PairShapeProbeProgram", "PairShapeProbeCut",
    "PairShapeProbeReject", "PairShapeProbePath", "PairShapeProbeTyping", "PairShapeProbeRaise",
    "PairShapeProbeResidual", "PairShapeProbeDetector", "PairShapeProbePaint",
    "PairShapeProbeWire", "PairShapeProbeDelay", "PairShapeProbeSupply",
    "PairShapeProbeCriterion", "PairShapeHeight", "PairShapeSmall", "PairShapeBoundary",
    "PairShapeSharing", "PairShapeExact",
)
SPECTRUM_FILES = (
    "SpectrumTest", "SpectrumStop", "SpectrumRow", "SpectrumPack", "SpectrumCongr",
    "SpectrumFactor", "SpectrumTerm", "SpectrumEdge", "SpectrumReduce", "SpectrumTemplate",
    "SpectrumLabels", "SpectrumConsistent", "SpectrumCombine", "SpectrumExact",
    "SpectrumRestore", "SpectrumCriterion", "SpectrumAppend", "SpectrumSharp",
)
LIFT_SITE_FILES = (
    "LiftSiteGraph", "LiftSiteWalk", "LiftSitePort", "LiftSiteProbe", "LiftSiteTrim",
    "LiftSiteCopies", "LiftSiteBind", "LiftSiteChoice", "LiftSiteAction", "LiftSitePack",
    "LiftSiteFactor", "LiftSiteTerm", "LiftSiteEdge", "LiftSiteReduction", "LiftSiteSelect",
    "LiftSiteCriterion", "LiftSiteTag", "LiftSiteTagWords", "LiftSiteLocal", "LiftSiteFork",
    "LiftSiteLet", "LiftSiteSink", "LiftSiteUnpack", "LiftSiteLimit", "LiftSiteExample",
)
FACES_FILES = (
    "FacesFixed", "FacesJoin", "FacesNode", "FacesView", "FacesLink", "FacesForward",
    "FacesBackward", "FacesGlue", "FacesCoordinates", "FacesRead", "FacesRealize",
    "FacesSemantic", "FacesCriterion", "FacesFork",
)
PALETTE_FILES = (
    "PaletteGraph", "PaletteAmbient", "PaletteClose", "PaletteChoice", "PaletteFamily",
    "PaletteSelect", "PaletteProgram", "PaletteForward", "PaletteJoint", "PaletteInvert",
    "PaletteExecute", "PaletteDecode", "PaletteCompiler", "PaletteGroups", "PaletteCriterion",
    "PaletteReduction", "PaletteChain", "PaletteShared",
)
APERIODIC_FILES = (
    "AperiodicWord", "AperiodicMachine", "AperiodicWindow", "AperiodicPeriod", "AperiodicStay",
    "AperiodicFinite", "AperiodicMotion", "AperiodicSearch", "AperiodicZeros",
    "AperiodicEscape", "AperiodicSmart", "AperiodicExample",
)
LONG_PATH_FILES = (
    "LongPathTerm", "LongPathPositive", "LongPathOpen", "LongPathWindow",
    "LongPathBudget", "LongPathRoute", "LongPathChain", "LongPathGrowth",
    "LongPathShort", "LongPathHierarchy", "LongPathSize", "LongPathPeriod",
)
ADAPTER_FILES = (
    "AdapterTerm", "AdapterTable", "AdapterPack", "AdapterNetwork",
    "AdapterIncompatible", "AdapterCopy", "AdapterSharing", "AdapterSchedule",
    "AdapterCompatible", "AdapterCriterion",
)
MISMATCH_FILES = (
    "MismatchFlag", "MismatchRange", "MismatchDouble", "MismatchGeneralize",
    "MismatchLabels", "MismatchRecover", "MismatchRealize", "MismatchBlend",
    "MismatchCriterion", "MismatchStrict",
)
NORMAL_WALK_FILES = (
    "WalkNormalSub", "WalkNormalField", "WalkNormalApply", "WalkNormalPair",
    "WalkNormalTuple", "WalkNormalSyntax", "WalkNormalRoute", "WalkNormalCell",
    "WalkNormalRecover", "WalkNormalProgram", "WalkNormalHierarchy",
)
FOLD_FILES = ("FoldLet", "FoldList", "FoldBind", "FoldTuple", "FoldLayout",
              "FoldProgram", "FoldExpose", "FoldReflect", "FoldExact",
              "FoldWalk", "FoldLap", "FoldHierarchy", "FoldExample", "FoldProject")
RETURN_FILES = ("ReturnJoin", "ReturnPath", "ReturnPower", "ReturnSlots",
                "ReturnCircuit", "ReturnHierarchy", "ReturnCoverage", "ReturnTest",
                "ReturnFinite", "ReturnExamples")
CYCLIC_FILES = ("CyclicLength", "CyclicMax", "CyclicGain", "CyclicSync",
                "CyclicChoice", "CyclicTriple", "CyclicUnfold", "CyclicRoute",
                "CyclicTables", "CyclicGrowth", "CyclicCriterion", "CyclicValid",
                "CyclicScan", "CyclicTest", "CyclicSharp", "CyclicLeast", "Cyclic")
REJOIN_FILES = ("RejoinLoop", "RejoinAction", "Rejoin")
DUAL_FILES = ("DualSync", "DualChoice", "DualDelay", "DualRoute",
              "DualFork", "DualSingle", "Dual", "DualExamples")

ATOMIC = ["TLCA12.Atomic." + n for n in ("lower", "context", "two", "repeated")]
ATOMIC += ["TLCA12.Selected." + n for n in (
    "saturated", "projection", "splice", "one", "atThree", "atIdentity",
)]

SCHEMES = ["TLCA12.Scheme." + name for name in (
    "opening", "introduce", "eliminate", "pack", "unpack", "iff_solution", "compile",
    "commutingRuns", "outRuns", "inRuns", "noRuns", "hierarchy", "factor", "exchange",
    "Action.congr", "Action.commute", "compatibleRuns", "exactOrder", "Machine.realize",
    "detector", "inputs", "hard", "join", "obstruct", "instantiate", "arrow", "someArrowDown",
    "separation", "sameOrder", "sameArrow", "strict", "criterion", "arrowCriterion",
    "cuts", "labelMachine", "required", "interpolation", "Checks.apart", "Checks.related",
    "Checks.repeated", "Checks.empty", "Checks.exact", "Checks.nested", "Checks.conflict",
    "Checks.allAtZero", "Checks.noItems", "Checks.badIndex",
    "common", "Checks.inhabited", "Checks.chooseBoth", "Checks.cannotChooseBoth",
)]


def run(*args, **opts):
    return subprocess.run(args, cwd=ROOT, check=True, **opts)


def output(*args):
    return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()


def check_package():
    [entry] = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if entry["rev"] != PIN or entry["inputRev"] != PIN or entry["url"] != UPSTREAM:
        raise SystemExit("Wrong package or revision in the Lake manifest")
    git = ("git", "-C", ".lake/packages/fomega-typability")
    if output(*git, "rev-parse", "HEAD") != PIN or output(*git, "status", "--porcelain"):
        raise SystemExit("Missing pin or local changes to the external proof")
    print("External proof", PIN, flush=True)


def audit_dependencies(roots, report, allowed):
    deps = {}
    for name in roots:
        tag = re.escape("'" + name + "'")
        match = re.search(tag + r" depends on axioms:\s*\[([^\]]*)\]", report)
        if match:
            names = [a.strip() for a in match[1].split(",")]
        elif re.search(tag + r" does not depend on any axioms", report):
            names = []
        else:
            raise SystemExit(f"Missing axiom report for {name}")
        if set(names) - set(allowed):
            raise SystemExit(f"Unexpected axioms for {name}: {names}")
        deps[name] = names
    return deps


def replay(module, roots, folder):
    policy = json.loads((ROOT / "nanoda.json").read_text())
    allowed = ["propext", "Classical.choice", "Quot.sound"]
    if (policy["permitted_axioms"] != allowed or
            policy["unpermitted_axiom_hard_error"] is not True):
        raise SystemExit("Unexpected Nanoda axiom policy")
    policy["pp_declars"] = [n for n in policy["pp_declars"] if n in roots]
    config = folder / "config.json"
    config.write_text(json.dumps(policy))
    audit = folder / "Audit.lean"
    audit.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in roots))
    report = output("lake", "env", "lean", "-DwarningAsError=true", str(audit))
    print(report, flush=True)
    deps = audit_dependencies(roots, report, allowed)
    proof = folder / "proof.ndjson"
    with proof.open("wb") as stream:
        run("lake", "env", "leanexport", module, "--", *roots, stdout=stream)
    lean = output("lake", "env", "leanchecker", "--from-export", str(proof))
    print(lean, flush=True)
    with proof.open("rb") as stream:
        nano = run("lake", "env", "nanoda_bin", str(config), stdin=stream,
                   stdout=subprocess.PIPE, text=True).stdout
    print(nano, end="", flush=True)
    count = re.search(r"Checked ([1-9][0-9]*) declarations with no errors", nano)
    if "Lean default kernel accepts the solution" not in lean or not count:
        raise SystemExit("Missing kernel acceptance")
    with proof.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return dict(axioms_by_theorem=deps, declarations=int(count[1]), export_sha256=digest,
                leanchecker="PASS", nanoda="PASS")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--theorem", action="store_true", help="Export just collapse and its dependencies")
    mode.add_argument("--networks", action="store_true", help="Replay the network classification and controls")
    mode.add_argument("--interfaces", action="store_true", help="Replay the prescribed shape theorem and controls")
    mode.add_argument("--cost", action="store_true", help="Replay the proof-size hierarchy")
    mode.add_argument("--height", action="store_true", help="Replay the normalized height comparison")
    mode.add_argument("--colors", action="store_true", help="Replay literal atoms and labelled arrow trees")
    mode.add_argument("--shared", action="store_true", help="Replay proof size with shared entries")
    mode.add_argument("--schemes", action="store_true", help="Replay substitution paths and receiver constraints")
    mode.add_argument("--small", action="store_true", help="Replay short witnesses and size lower bounds")
    mode.add_argument("--offsets", action="store_true", help="Replay substitution networks and composition")
    mode.add_argument("--atomic", action="store_true", help="Replay exact atomic and projection judgments")
    mode.add_argument("--consequences", action="store_true", help="Replay all results, examples and reductions")
    cli.add_argument("--receipt", type=Path, help="Save a JSON receipt on success (choose a new path)")
    args = cli.parse_args()
    if args.receipt and args.receipt.exists():
        cli.error("receipt already exists")
    version = output("lean", "--version")
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Use the Lean version pinned in bridge/lean-toolchain")
    module, roots = ("TLCA12", ["TLCA12.collapse"]) if args.theorem else (
        "TLCA12.Paper", CORE + BOUNDARY)
    if args.networks:
        module, roots = "TLCA12.NetworkChecks", NETWORKS
    if args.interfaces:
        module, roots = "TLCA12.InterfaceChecks", INTERFACES
    if args.cost:
        module, roots = "TLCA12.Cost", COST
    if args.height:
        module, roots = "TLCA12.Tower", HEIGHT
    if args.colors:
        module, roots = "TLCA12.ColorTests", COLORS
    if args.shared:
        module, roots = "TLCA12.Shared", SHARED
    if args.schemes:
        module, roots = "TLCA12.SchemeExamples", SCHEMES
    if args.small:
        module, roots = "TLCA12.SmallCheck", SMALL
    if args.offsets or args.consequences:
        run("lake", "build", "--wfail", "TLCA12.OffsetChecks", "TLCA12.RejoinChoice",
            "TLCA12.RejoinTable", "TLCA12.RejoinRoute")
    if args.atomic or args.consequences:
        run("lake", "build", "--wfail", "TLCA12.Atomic")
    if args.offsets or args.atomic:
        if args.offsets:
            module, roots = "TLCA12.Offsets", OFFSETS
            files = ("OffsetLoop", "OffsetCut", *REJOIN_FILES, *DUAL_FILES, *CYCLIC_FILES, *RETURN_FILES, *FOLD_FILES, *NORMAL_WALK_FILES, *MISMATCH_FILES, *ADAPTER_FILES, *LONG_PATH_FILES, *APERIODIC_FILES, *PALETTE_FILES, *FACES_FILES, *LIFT_SITE_FILES, *SPECTRUM_FILES, *PAIR_SHAPE_FILES, *WALK_TEST_FILES, *CROSS_TEST_FILES, *PAIR_SPLIT_FILES, *RAY_TEST_FILES, *SPAN_TEST_FILES, *PATTERN_FILES, *DECISION_FILES, *PARAMETER_FILES, "Offsets")
        else:
            module, roots = "TLCA12.Selected", ATOMIC
            files = ("Selected",)
        run("lake", "build", module)
        for name in files:
            run("lake", "env", "lean", "-DwarningAsError=true", f"TLCA12/{name}.lean")
    else:
        run("lake", "build", "--wfail", module)
    check_package()
    if args.consequences:
        run("lake", "build", "--wfail", "TLCA12.NetworkChecks")
        run("lake", "build", "--wfail", "TLCA12.InterfaceChecks")
        run("lake", "build", "--wfail", "TLCA12.Tower")
        run("lake", "build", "--wfail", "TLCA12.ColorTests")
        run("lake", "build", "--wfail", "TLCA12.Shared")
        run("lake", "build", "--wfail", "TLCA12.SchemeExamples")
        run("lake", "build", "--wfail", "TLCA12.SmallCheck")
        module = "TLCA12.Replay"
        roots += EXTRA + NETWORKS + INTERFACES + COST + HEIGHT + COLORS + SHARED + SCHEMES + ATOMIC + OFFSETS + SMALL
        # Older imports use some names deprecated since their pinned Lean 4.33.1.
        run("lake", "build", module)
        for name in ("Consequences", "Last", "Requests", "Selected", "OffsetLoop", "OffsetCut",
                     *REJOIN_FILES, *DUAL_FILES, *CYCLIC_FILES, *RETURN_FILES, *FOLD_FILES, *NORMAL_WALK_FILES, *MISMATCH_FILES, *ADAPTER_FILES, *LONG_PATH_FILES, *APERIODIC_FILES, *PALETTE_FILES, *FACES_FILES, *LIFT_SITE_FILES, *SPECTRUM_FILES, *PAIR_SHAPE_FILES, *WALK_TEST_FILES, *CROSS_TEST_FILES, *PAIR_SPLIT_FILES, *RAY_TEST_FILES, *SPAN_TEST_FILES, *PATTERN_FILES, *DECISION_FILES, *PARAMETER_FILES, "Offsets", "Replay"):
            run("lake", "env", "lean", "-DwarningAsError=true", f"TLCA12/{name}.lean")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as folder:
        result = replay(module, roots, Path(folder))
    if args.receipt:
        git = (ROOT.parent / ".git").exists()
        result.update(commit=output("git", "rev-parse", "HEAD") if git else None,
                      clean=not output("git", "status", "--porcelain") if git else None,
                      upstream=UPSTREAM, revision=PIN, toolchain=version, module=module)
        with args.receipt.open("x") as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write("\n")
        print(f"Receipt written to {args.receipt}")


if __name__ == "__main__":
    main()
