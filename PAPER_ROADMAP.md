# Paper roadmap: Test supermartingales are complete for locally defined sequential hypotheses

Paper: RemyDegenne/Khurana2026Test · LMLExplore 6e7d983ce1dc · LMLRoadmaps a61e88a0740c · Refreshed 2026-12-12

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | E-processes valid at the bounded stopping times, and test supermartingales, for a composite null | exists | `ProbabilityTheory.IsEProcess` | – | |
| R2 | The filtration of the past observations on sequences | exists | `MeasureTheory.Filtration.piLT` | – | |
| R3 | Analytic sets: closure properties, Lusin separation, capacitability, null measurability for every s-finite measure | exists | `MeasureTheory.AnalyticSet.nullMeasurableSet` | – | |
| R4 | The Jankov–von Neumann uniformization theorem | exists | `MeasureTheory.AnalyticSet.exists_measurable_uniformization` | – | |
| R5 | Upper and lower semianalytic functions, their API, and the analytic sandwich | exists | `MeasureTheory.UpperSemianalytic` | – | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` |
| R6 | Sums, finite sums and products by a Borel function of upper semianalytic functions with values in [0, ∞] | target | EValues 4.4 | PR #927 | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` |
| R7 | The laws on a Polish space with the weak topology: second countability, and the Giry σ-algebra as the Borel σ-algebra | exists | `MeasureTheory.instSecondCountableTopologyProbabilityMeasure` | – | |
| R8 | The laws on a Polish space form a Polish space | staged | S1 | todo | `ForLMLExplore/MeasureTheory/Measure/ProbabilityMeasure/Polish.lean` |
| R9 | Universally measurable sets and functions, and their Borel modifications | staged | S2 | proved | `ForLMLExplore/MeasureTheory/Measure/UniversallyMeasurable.lean`, `ForLMLExplore/MeasureTheory/Measure/ProbabilityMeasure/CountablyGenerated.lean` |
| R10 | Integration against a law preserves upper semianalytic functions | staged | S3 | todo | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemianalyticIntegral.lean` |
| R11 | Universally measurable near-maximizers of an upper semianalytic function over the sections of an analytic set | staged | S4 | todo | `ForLMLExplore/MeasureTheory/Constructions/Polish/SemianalyticSelection.lean` |
| R12 | The first reflection theorem for coanalytic sets, and its dual form for analytic sets | staged | S5 | proved | `ForLMLExplore/SetTheory/Descriptive/Tree.lean`, `ForLMLExplore/MeasureTheory/Constructions/Polish/TreeRank.lean`, `ForLMLExplore/MeasureTheory/Constructions/Polish/Reflection.lean` |
| R13 | The Ionescu–Tulcea theorem | exists | `ProbabilityTheory.Kernel.traj` | – | |
| R14 | Countably many pairwise disjoint sets of positive measure, for the nondomination criterion | exists | `MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion` | – | |
| R15 | The null of a mean in a convex set: effective domain, support function, bets, affine e-variables | exists | `ProbabilityTheory.meanNull` | – | |
| R16 | The one-step complete class for a mean in a convex set | target | EValues 1.4 | PR #920 | `ForLMLExplore/EValues/MeanNull/CompleteClass.lean` |
| R17 | Prokhorov's theorem | exists | `isCompact_closure_of_isTightMeasureSet` | – | |
| R18 | The sub-Gaussian null | exists | `ProbabilityTheory.subgaussianNull` | – | |
| R19 | The Wasserstein distance: weak lower semicontinuity, the Kantorovich–Rubinstein inequality, the distance to a point mass | exists | `TauCeti.wassersteinEDist` | – | |
| R20 | Histories, local models, selections, path laws, robust stopped values and Snell envelopes: the definitions | paper | | proved | `KF2026/Defs.lean` |
| R21 | Area A: path laws of universally measurable selections, and bounded-stopping validity | paper | | proved | `KF2026/PathLaw.lean`, `KF2026/StoppingTime.lean`, `KF2026/Lemma2_2.lean`, `KF2026/Lemma3_1.lean` |
| R22 | Area B: the one-step upper expectation of an analytic local model | paper | | todo | `KF2026/Lemma3_2.lean` |
| R23 | Area C: the finite-horizon and infinite-horizon robust Snell envelopes | paper | | todo | `KF2026/Proposition3_3.lean`, `KF2026/Theorem3_4.lean` |
| R24 | Area D: Borel hulls with the same robust stopped-value cost, and the reflection of processes | paper | | todo | `KF2026/Proposition4_1.lean`, `KF2026/Proposition4_2.lean` |
| R25 | Area E: test supermartingales are complete for locally defined sequential hypotheses | paper | | todo | `KF2026/Proposition4_3.lean`, `KF2026/Theorem5_1.lean` |
| R26 | Area F1: the bounded conditional mean model and its analytic extension | paper | | proved | `KF2026/BoundedMean.lean`, `KF2026/PropositionE_1.lean`, `KF2026/PropositionE_3.lean`, `KF2026/RunningExampleConcavification.lean`, `KF2026/RunningExampleNonBorel.lean`, `KF2026/Example6_1.lean`, `KF2026/Example6_5.lean` |
| R27 | Area F2: stochastic dominance, sub-Gaussianity, Wasserstein balls, and the finite-feature obstruction | paper | | todo | `KF2026/Example6_2.lean`, `KF2026/Example6_3.lean`, `KF2026/Example6_4.lean` |

## Notes

- **Pull requests of another paper.** #927 (R6) and #920 (R16) port items of
  `RemyDegenne/Clerico2026Sequential`: their bodies have that paper's name and its item numbers (R14
  and R11 there). A refresh here must look them up by number, since the search by this paper's name
  does not find them. Open no second pull request for these items.
- R1: `ProbabilityTheory.IsEProcess` asks for validity at the bounded stopping times, and
  `ProbabilityTheory.IsTestSupermartingale` is the composite notion of [KF26].
- R2: time `t` of `Filtration.piLT` is generated by the coordinates `i < t`, so that it is generated
  by `history t` (R20). `MeasureTheory.Filtration.naturalLT_eval_le_comap` is one inclusion, the one
  that writes an adapted process as a function of the history (Theorem 5.1 of [KF26]).
- R3, R4: in Tau Ceti, except Lusin's separation theorem, which is Mathlib's. R4 selects measurably for
  the σ-algebra that the analytic sets generate, and
  `TauCeti.MeasureTheory.nullMeasurable_of_measurable_generateFrom_analyticSet` gives null
  measurability for every s-finite measure, so universal measurability in the sense of R9.
- R5: `SemiAnalytic.lean` is a copy made before LMLExplore had these functions (#901, at the pin).
  LMLExplore names them `UpperSemianalytic` and `LowerSemianalytic`, with the same definitions.
  - The local `UpperSemiAnalytic` is in the headline statements, whose challenges are frozen, so it
    stays until the final bump, which renames it there.
  - **The copy clashes with LMLExplore.** Both declare
    `MeasureTheory.AnalyticSet.image_of_measurable`,
    `MeasureTheory.AnalyticSet.preimage_of_measurable` and
    `MeasureTheory.exists_measurable_ereal_rat_le_le_of_analyticSet`. No file can import the copy
    together with `LMLExplore.MeasureTheory.Constructions.Polish.Analytic` or `.Semianalytic`. At the
    pin no other LMLExplore module imports these two. Use the copy until the bump.
- R6: the copy has them, with no `sorry`, as `UpperSemiAnalytic.ennreal_add`, `ennreal_finsetSum` and
  `ennreal_mul_left`. #927 names them `UpperSemianalytic.add_ennreal`, `finsetSum_ennreal` and
  `mul_left_ennreal`, and adds the lower semianalytic versions. R10 uses them. The other lemmas of the
  copy that LMLExplore lacks (`coe_ereal`, `sub_const_ereal`, `ite_bot`,
  `exists_measurable_rat_le_le_of_analyticSet`) serve only Clerico2026Sequential.
- R7: the Borel σ-algebra is `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`. Metrizability is
  Mathlib's. Instance search finds the three for a Polish space with its Borel σ-algebra, hence also
  that the σ-algebra of the laws is countably generated, which R9 needs for the selections.
- R8: at the pin instance search finds neither `PolishSpace (ProbabilityMeasure Y)` nor
  `StandardBorelSpace (ProbabilityMeasure Y)`. One route is through Tau Ceti's Wasserstein space of
  order `1` for a bounded complete metric of `Y`. It is complete
  (`TauCeti.WassersteinSpace.instCompleteSpace`) and separable
  (`TauCeti.WassersteinSpace.separableSpace`), and its topology is finer than the weak one
  (`TauCeti.WassersteinSpace.continuous_toProbabilityMeasure`). The converse, for a bounded metric,
  should follow from
  `TauCeti.WassersteinSpace.isCompact_closure_of_isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le`
  and Mathlib's `MeasureTheory.isTightMeasureSet_of_isCompact_closure`. The other route is the
  completeness of the Lévy–Prokhorov metric. Neither is written yet.
- R9: the file has the σ-algebra of the universally measurable sets, for which the universally
  measurable functions are the measurable ones, closure under composition, pairs, countable suprema
  and indicators, null measurability for every s-finite measure, Lemma A.1 of [KF26]
  (`UniversallyMeasurable.aemeasurable`, and `exists_kernel_ae_eq` for the maps into the laws), and
  the integral of a universally measurable function against a universally measurable family of laws.
  - `CountablyGenerated.lean` has that the Giry σ-algebra of `ProbabilityMeasure α` is countably
    generated when the σ-algebra of `α` is, with no topology. So Lemma A.1 for kernels, and Lemma 2.2
    of [KF26], need only a countably generated space.
  - Of S2, only the universal measurability of the analytic sets, and of the functions measurable for
    the σ-algebra they generate, is not there: it goes with Lemma C.1 of [KF26], in R11.
- R10: [BS96, Proposition 7.48]. With R6, the integral of `h` is the supremum over `n` of the dyadic
  sums `∑ k ∈ Icc 1 (n * 2 ^ n), 2⁻ⁿ * Q {y | k * 2⁻ⁿ < h (x, y)}`. What remains is that
  `(x, Q) ↦ Q {y | (x, y) ∈ A}` is upper semianalytic for an analytic `A`. Write `A` as the projection
  of a Borel `C ⊆ X × Y × (ℕ → ℕ)`: the mass exceeds `c` exactly when some law on `Y × (ℕ → ℕ)` with
  first marginal `Q` gives mass more than `c` to the section of `C` at `x`, by R4. So the superlevel
  set is the projection of a Borel set, where R8 is used for the laws on `Y` and on `Y × (ℕ → ℕ)`.
- R11: [BS96, Proposition 7.50]. That the supremum `v` is upper semianalytic is
  `UpperSemianalytic.biSup_right` or `iSup_right` (R5).
  - **The proof sketched in the blueprint (`prp:near-maximizers`) has a gap.** It applies R4 to
    `{(x, a) ∈ G | v x - δ < h (x, a)}`, which need not be analytic: `v` is only upper semianalytic, so
    the sets `{v < c}` are coanalytic. [KF26, Proposition C.4] only cites [BS96], so this is not an
    error of the paper.
  - A proof for bounded `h`: for each integer `k`, the set `{(x, a) ∈ G | k δ < h (x, a)}` is analytic
    and projects onto `{k δ < v}`. Let `φ k` be its selection by R4, and take `φ k` on
    `{k δ < v ≤ (k + 1) δ}`. These sets are differences of analytic sets and they partition `X`, so the
    selection is measurable for the σ-algebra that the analytic sets generate, hence universally
    measurable.
  - The item also has that upper semianalytic functions are universally measurable ([KF26, Lemma C.1],
    `lem:usa-universally-measurable`), from R3, since the intervals `(c, ∞]` generate the Borel
    σ-algebra.
- R12: [Kec95, Theorem 35.10], and the dual form of Theorem D.1 of [KF26], which R24 uses as
  `MeasureTheory.exists_measurableSet_superset_of_coanalyticOnAnalytic`. Its hypothesis,
  `MeasureTheory.CoanalyticOnAnalytic`, tests only the families indexed by `ℕ → ℕ`, and
  `CoanalyticOnAnalytic.analyticSet_not` extends it to every Polish space.
  - The proof does not use ranks of coanalytic sets as such. It compares trees by length-preserving
    monotone maps (`Descriptive.Tree.HasMonotoneMap`), and uses Tau Ceti's boundedness theorem
    (`MeasureTheory.AnalyticSet.exists_treeRank_lt_omega_one_of_isClosed`) once, for the codes of the
    well-founded trees.
  - `Tree.lean` extends Tau Ceti's `TauCeti/SetTheory/Descriptive/Tree.lean`. A port can be split in
    two: `Tree.lean` with `TreeRank.lean`, then `Reflection.lean`.
- R13: the histories of `Kernel.traj` are indexed by `Finset.Iic n`, and its kernels start after time
  `0`, while those of R20 are indexed by `Fin t` and start from the empty history.
- R14: [KF26, Proposition E.1] (`lem:nondomination`) takes a few lines from it: if a σ-finite `ν`
  dominates uncountably many laws `Q i`, each with `Q i (A i) ≠ 0` for pairwise disjoint measurable
  `A i`, then `ν (A i) > 0` for uncountably many `i`. Stated for `IsLocallyDominated` (R20), it is
  `not_isLocallyDominated_of_uncountable` in `KF2026/PropositionE_1.lean`. R26 uses it, and R27 will.
- R15: a finite-feature null (`IsFiniteFeatureNull`, R20) is `ProbabilityTheory.meanNull Φ S` as a set
  of measures, by `ProbabilityTheory.mem_meanNull_iff`.
- R16: Proposition 1 of [Cle26b], which R27 uses for the finite-feature obstruction. The outline plans
  to copy it from Clerico2026Sequential with its `MeanNull` library. `MeanNull/Basic.lean` is at the
  pin now, so only the complete class is needed: copy it from the branch of #920, which is written on
  LMLExplore's form of that library, with the lemmas it adds to other files. The features of #920 are
  in an inner product space, and those of [KF26, (8)] in `Fin d → ℝ`.
- R18: `ProbabilityTheory.mem_subgaussianNull_iff` writes it with the bounds
  `∫⁻ exp (l x - l² / 2) ≤ 1`, closed conditions for the weak topology by
  `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`. Its weak compactness is not in LMLExplore.
- R19: `TauCeti.lowerSemicontinuous_wassersteinEDist`,
  `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one` (the inequality that the betting
  factors need) and `TauCeti.wassersteinEDist_dirac_left`.
- R21: what the other areas use. `IsPathLaw.condLExp_history_succ` is Lemma B.4 of [KF26],
  `IsPathLaw.setLIntegral_history_succ` its integrated form on the events of the past, and
  `IsPathLaw.setLIntegral_history_succ_le` turns `T_t f ≤ g` into the supermartingale inequality of
  Theorem 3.4 and Proposition 4.3. `exists_isPathLaw` gives a path law to every selection. For the
  Snell argument of Proposition 3.3, `firstContact M E N` is the paper's `τ*`, with
  `isBoundedUnivStoppingTime_firstContact`, `apply_firstContact_eq` and
  `apply_ne_of_lt_firstContact`; `IsBoundedUnivStoppingTime.exists_setOf_lt_eq` writes `{t < τ}` as
  an event of the history of length `t`. These lemmas ask that the functions of the histories are
  universally measurable, which upper semianalytic ones are by Lemma C.1 (R11).
- R21–R27 follow the areas of `notes/blueprint-outline.md`, so that rounds run in parallel can claim
  them. With the library items: A has R21 and R9; B has R22, R8, R10 and R11; C has R23; D has R24 and
  R12; E has R25; F1 has R26; F2 has R27 and R16. R12 depends on no other area.
- R26, R27: `KF2026/BoundedMean.lean` has the two-point laws (`twoPointLaw`, with their integrals) and
  the nondomination of the laws with mean `m`; a set of laws that contains a set that is not locally
  dominated is not either, by `IsLocallyDominated.mono` (`KF2026/PropositionE_1.lean`).
- R20, R25: for an analytic local model, the hypothesis `localNull K` should be LMLExplore's
  `ProbabilityTheory.sequentialNull`, for the one-step nulls `K t (history t ω)` that depend on the
  past, the coordinates and `Filtration.piLT`: a Borel modification of a selection is a kernel with
  values in `K` almost surely, and a kernel with values in `K` almost surely is corrected on a null set
  by R4. This is not checked in Lean, and the paper does not need it. Theorem 5.1 of [KF26] would then
  be a complete class theorem for sequential nulls, next to the bullet "From one-step to sequential
  complete classes" of EValues 4.4, with Borel test supermartingales and no finitely supported laws.

## Proposed targets

References: [BS96] D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
Case*, Athena Scientific, 1996; [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Springer,
1995; [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
sequential hypotheses*, version of August 30, 2026; [Par67] K. R. Parthasarathy, *Probability
Measures on Metric Spaces*, Academic Press, 1967.

### S1. The space of laws on a Polish space

For a Polish space `X` with its Borel σ-algebra, prove that `ProbabilityMeasure X` and `FiniteMeasure X`,
with the topology of weak convergence, are Polish spaces [Kec95, Theorem 17.23; Par67, Chapter II,
Section 6]. Prove the metric form: the Lévy–Prokhorov metric of a complete separable metric space is
complete. Deduce that for a standard Borel space `X`, with no topology, the Giry σ-algebra makes
`ProbabilityMeasure X` a standard Borel space. LMLExplore has the separability and second countability
of `ProbabilityMeasure X`, and Tau Ceti that its Borel σ-algebra is the Giry σ-algebra.

### S2. Universally measurable sets and functions

Define the universally measurable sets of a measurable space, null measurable for every probability
measure, the σ-algebra that they form, and the universally measurable functions, with the equivalence
between the definition by null measurability and measurability for that σ-algebra [BS96, §7.7]. Prove:

- the same for every s-finite measure;
- closure under composition (both functions being only universally measurable), pairs and countable
  suprema;
- for a countably generated codomain, the equality almost everywhere with a measurable function, for
  every s-finite measure [KF26, Lemma A.1];
- that the Giry σ-algebra of `ProbabilityMeasure X` is countably generated when the σ-algebra of `X`
  is, so that a universally measurable map into the laws is almost everywhere equal to a Markov kernel;
- that analytic sets, and the functions measurable for the σ-algebra they generate, are universally
  measurable, from Tau Ceti's `MeasureTheory.AnalyticSet.nullMeasurableSet`;
- on standard Borel spaces, that `x ↦ ∫⁻ y, f (x, y) ∂(κ x)` is universally measurable when `f` and the
  probability kernel `κ` are.

### S3. Integration of semianalytic functions

Let `X` and `Y` be Polish spaces and `f : X × Y → ℝ≥0∞` upper semianalytic
(`MeasureTheory.UpperSemianalytic`). Prove that `(x, Q) ↦ ∫⁻ y, f (x, y) ∂Q` is upper semianalytic on
`X × ProbabilityMeasure Y`, and deduce that `x ↦ ∫⁻ y, f (x, y) ∂(κ x)` is, for a Borel kernel `κ`
[BS96, Proposition 7.48]. Include the case of an indicator, that `(x, Q) ↦ Q {y | (x, y) ∈ A}` is upper
semianalytic for an analytic `A`, and the lower semianalytic versions. Prerequisite: S1.

### S4. Measurable near-maximizers of semianalytic functions

Let `X` and `Y` be Polish spaces, `Y` nonempty, `G ⊆ X × Y` analytic and `f : X × Y → EReal` upper
semianalytic. Let `v x` be the supremum of `f (x, y)` over the section of `G` at `x`. Prove that, for
every `δ > 0`, some universally measurable `φ : X → Y` satisfies, at every `x` whose section is
nonempty, `(x, φ x) ∈ G` and `v x - δ ≤ f (x, φ x)` when `v x < ∞`, `δ⁻¹ ≤ f (x, φ x)` when `v x = ∞`;
and that `φ` can moreover attain the supremum at every `x` where it is attained [BS96,
Proposition 7.50]. LMLExplore has that `v` is upper semianalytic, and Tau Ceti the Jankov–von Neumann
theorem. Include that upper and lower semianalytic functions are universally measurable [KF26,
Lemma C.1]. With S3, this is the theory of dynamic programming with Borel costs and analytic
constraints, where optimal policies need not be Borel. Prerequisite: S2.

### S5. Coanalytic ranks and the first reflection theorem

For a Polish space `X`, prove the first reflection theorem: if a property `Φ` of subsets of `X` is `Π¹₁`
on `Π¹₁` (for every Polish `Z` and coanalytic `A ⊆ Z × X`, the `z` whose section `A_z` has `Φ` form a
coanalytic set), then every coanalytic set with the property contains a Borel set with the property
[Kec95, Theorem 35.10]. Prove the dual form: if `Φ` is `Π¹₁` on `Σ¹₁`, every analytic set with the
property is contained in a Borel set with the property [KF26, Theorem D.1]. The layer should build the
tools of general use: the comparison of the ranks of two trees by monotone maps, the `Π¹₁`-rank that a
coanalytic set gets from its trees, with Borel sublevel sets, and the boundedness theorem for analytic
subsets of a coanalytic set [Kec95, §§34–35]. Tau Ceti has the ranks of well-founded trees and their
boundedness over an analytic family (`MeasureTheory.AnalyticSet.exists_treeRank_lt_omega_one`).
