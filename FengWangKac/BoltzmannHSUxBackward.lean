import FengWangKac.BoltzmannHSUxReadout

/-! # Backward particle flow tested against a rough moving tensor law -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
/-- Terminal observables between zero and one, supported in a finite energy sector. -/
structure Terminal (n : ℕ) where
  test : State n
  nonneg : 0 ≤ test
  level : ℝ
  upper : test ≤ (lowEnergy_sector level n).constant 1

variable (B₀ : Terminal n) (hn : 2 ≤ n) (hw : W.pair.Bounded L)

def backward (B₀ : Terminal n) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (T s : ℝ) :=
  (particleForm hn hw).flow (T-s) B₀.test

def probe (B₀ : Terminal n) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (u : ℝ → Velocity → ℝ) (T s : ℝ) :=
  pairingL1 (backward B₀ hn hw T s) (tensorClass n (u s))

theorem backward_subunit (ht : t ≤ T) : Subunit (backward B₀ hn hw T t) := by
  have hs := (lowEnergy_sector B₀.level n)
  have he := Form.barrier (particle_abs hn hw) (sub_nonneg.mpr ht)
    (hs.energy_zero hn hw 1) B₀.upper
  have hp := Form.positive_flow (particle_abs hn hw) (sub_nonneg.mpr ht) B₀.nonneg
  filter_upwards [(Lp.coeFn_nonneg _).mpr hp,(Lp.coeFn_le _ _).mpr he,hs.constant_ae 1]
    with V hl hu hv
  refine ⟨hl,hu.trans ?_⟩
  rw [hv]
  by_cases h : V ∈ lowEnergy B₀.level n <;> simp [h]

theorem backward_continuous (T : ℝ) : Continuous (backward B₀ hn hw T) :=
  ((particleForm hn hw).continuous B₀.test).comp (continuous_const.sub continuous_id)

theorem probe_eq (hi : Integrable (u t)) (T : ℝ) :
    probe B₀ hn hw u T t = ∫ V, tensorDensity (u t) V * backward B₀ hn hw T t V :=
  integral_congr_ae ((tensorClass_eq hi n).mono fun V hv =>
    congrArg (· * backward B₀ hn hw T t V) hv)

theorem probe_nonneg (ht : t ≤ T) (hp : PositiveDensity (u t)) :
    0 ≤ probe B₀ hn hw u T t := by
  rw [probe_eq _ _ _ hp.integrable]
  exact integral_nonneg_of_ae ((backward_subunit B₀ hn hw ht).mono fun V hv =>
    mul_nonneg (tensorDensity_pos hp.pos V).le hv.1)

theorem probe_continuous (h : S.Limit φ u) (T : ℝ) :
    ContinuousOn (probe B₀ hn hw u T) (Icc 0 T) := by
  intro t ht
  have ht' := ((tensor_hasDeriv h ht.1 n).continuousWithinAt.mono
    (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ ha => ha.1))
  exact pairing_tendsto ((backward_continuous B₀ hn hw T).continuousWithinAt) ht'
    (mem_of_superset self_mem_nhdsWithin (fun _ ha => backward_subunit B₀ hn hw ha.2))
    (backward_subunit B₀ hn hw ht.2)

theorem tensor_two (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t)) (n : ℕ) :
    MemLp (tensorDensity (N := n) (u t)) 2 := by
  have hm := (tensor_joint h.joint n).comp (measurable_const (a := t) |>.prodMk measurable_id)
  have hi : Integrable (fun v => u t v ^ 2) := by
    refine (hp.integrable.add (h.cubic ht).integrable).mono'
      (((h.density t ht).measurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change u t v ^ 2 ≤ u t v + u t v ^ 3
    nlinarith only [hp.pos v,mul_nonneg (hp.pos v).le (sq_nonneg (u t v - 1))]
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  simp only [Function.comp_apply,id_eq,tensorDensity,← Finset.prod_pow]
  exact tensorDensity_integrable hi

theorem flow_tangent (hi : Integrable g) (hm : MemLp (tensorDensity (N := n) g) 2)
    (T t : ℝ) :
    HasDerivAt (fun s => pairingL1 (backward B₀ hn hw T s) (tensorClass n g))
      (-(∫ V, backward B₀ hn hw T t V * master W (tensorDensity g) V)) t := by
  have hd := (master_derivative hn hw B₀.test hm (T-t)).comp t
    ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
  simp only [zero_sub,mul_neg_one,Function.comp_def] at hd
  have he (s) : pairingL1 (backward B₀ hn hw T s) (tensorClass n g) =
      ∫ V, tensorDensity g V * backward B₀ hn hw T s V :=
    integral_congr_ae ((tensorClass_eq hi n).mono fun V hv =>
      congrArg (· * backward B₀ hn hw T s V) hv)
  simp only [he]
  exact hd

theorem probe_tangent (h : S.Limit φ u) (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t)) :
    HasDerivAt (probe B₀ hn hw u T)
      (pairingL1 (backward B₀ hn hw T t) (tensorSlope n (u t) (Viscosity.flux b γ (u t))) +
        -(∫ V, backward B₀ hn hw T t V * master W (tensorDensity (u t)) V)) t := by
  refine pairing_derivative (backward_continuous B₀ hn hw T).continuousAt
    ((tensor_hasDeriv h ht.1.le n).hasDerivAt (Ici_mem_nhds ht.1)) ?_
    (flow_tangent B₀ hn hw hp.integrable (tensor_two h ht.1.le hp n) T t)
  filter_upwards [Iic_mem_nhds ht.2] with s hs
  exact backward_subunit B₀ hn hw hs

end FengWangKac.Boltzmann.Continuation.Fluctuation
