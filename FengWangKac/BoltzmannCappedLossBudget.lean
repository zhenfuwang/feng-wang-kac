import FengWangKac.BoltzmannCappedLossEstimate

/-! # The time budget for potentials at a fixed density cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

theorem nearby (hM : 0 < M) (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < t)
    (hh : ∀ y ∈ Ico s t, ∃ z ∈ Ioc y t, Bound (u z) γ M K) :
    Bound (u t) γ M K := by
  let r := fun n : ℕ => max s (t-1/(n+1:ℝ))
  have hr (n : ℕ) : r n ∈ Ico s t :=
    ⟨le_max_left _ _,max_lt ht (sub_lt_self _ (by positivity))⟩
  choose τ hτ hw using (fun n => hh (r n) (hr n))
  have ha (n : ℕ) : 0 ≤ τ n := hs.trans ((hr n).1.trans (hτ n).1.le)
  have ht' := hs.trans ht.le
  have hτ' : Tendsto τ atTop (𝓝 t) := by
    have hm := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => t-1/(n+1:ℝ)) atTop (𝓝 t) by
        simpa only [sub_zero] using hm.const_sub t) tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (hτ n).1.le) fun n => (hτ n).2
  have hu : Tendsto (fun n => velocityL1 (u (τ n)) (u t)) atTop (𝓝 0) := by
    exact squeeze_zero (fun n => velocityL1_nonneg _ _) (fun n => hl.lipschitz (ha n) ht')
      (by simpa using ((hτ'.sub_const t).abs.const_mul S.modulus))
  obtain ⟨φ',_,hv⟩ := extract_ae (fun n => (hl.density _ (ha n)).integrable)
    (hl.density _ ht').integrable hu
  intro v
  exact expected_limit (fun n => hw (φ' n) v)
    (fun n w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (le_min ((hl.density _ (ha (φ' n))).nonneg w) hM.le))
    (hv.mono fun w h => (h.min tendsto_const_nhds).const_mul _)

theorem bound_of_above (hh : ∀ L > K, Bound g γ M L) : Bound g γ M K := by
  intro v
  refine ⟨(hh (K+1) (lt_add_one _) v).integrable,?_⟩
  by_contra! h
  obtain ⟨L,hL,hL'⟩ := exists_between h
  exact hL'.not_ge (hh L hL v).le

structure Majorant (u : ℝ → Velocity → ℝ) (γ M s T : ℝ) (Z : ℝ → ℝ) : Prop where
  integrable : IntegrableOn Z (Ioc s T)
  nonneg : ∀ᵐ t ∂volume.restrict (Ioc s T), 0 ≤ Z t
  bound : ∀ᵐ t ∂volume.restrict (Ioc s T), Bound (u t) γ M (Z t)

theorem Majorant.restrict (h : Majorant u γ M s T Z) (hs : s ≤ s₀) (ht : T₀ ≤ T) :
    Majorant u γ M s₀ T₀ Z := by
  have hp : Ioc s₀ T₀ ⊆ Ioc s T := Ioc_subset_Ioc hs ht
  exact ⟨h.integrable.mono_set hp,ae_mono (Measure.restrict_mono hp le_rfl) h.nonneg,
    ae_mono (Measure.restrict_mono hp le_rfl) h.bound⟩

theorem Majorant.cost (h : Majorant u γ M s T Z) (ht : s < T)
    (he : ∀ z ∈ Ioc s T, ¬ Bound (u z) γ M K) :
    K*(T-s) ≤ ∫ z in Ioc s T, Z z := by
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioc s T) := integrableOn_const measure_Ioc_lt_top.ne
  have hg : ∀ᵐ z ∂volume.restrict (Ioc s T), K ≤ Z z := by
    filter_upwards [h.bound,ae_restrict_mem measurableSet_Ioc] with z hz hm
    by_contra! hw
    exact he z hm (fun v => (hz v).trans hw.le)
  have hw := integral_mono_ae hK.integrable h.integrable hg
  rwa [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,mul_comm] at hw

theorem Majorant.interval (h : Majorant u γ M s T Z) (ht : t ∈ Icc s T) :
    IntervalIntegrable Z volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (h.integrable.mono_set (Ioc_subset_Ioc_right ht.2))

def liftLevel (b : Angular) (s r ε : ℝ) (Z : ℝ → ℝ) (t : ℝ) :=
  r * exp (2*b.betaTwo*(∫ y in s..t, Z y) + ε*(t-s))

theorem Majorant.continuous (h : Majorant u γ M s T Z)
    (ht : s ≤ T) (b : Angular) (r ε : ℝ) :
    ContinuousOn (liftLevel b s r ε Z) (Icc s T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (h.interval (right_mem_Icc.mpr ht)) left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  unfold liftLevel
  exact continuousOn_const.mul
    ((continuousOn_const.mul hc).add
    (continuousOn_const.mul (by fun_prop : ContinuousOn (fun t => t-s) (Icc s T)))).rexp

theorem Majorant.step (h : Majorant u γ M s T Z) (r : ℝ)
    (hy : y ∈ Icc s T) (ht : t ∈ Icc s T) (he : y ≤ t) (b : Angular) (ε : ℝ) :
    liftLevel b s r ε Z t = liftLevel b s r ε Z y *
      exp (2*b.betaTwo*(∫ x in Ioc y t, Z x) + ε*(t-y)) := by
  unfold liftLevel
  rw [mul_assoc r,← Real.exp_add,← intervalIntegral.integral_of_le he,
    ← intervalIntegral.integral_interval_sub_left (h.interval ht) (h.interval hy)]
  congr 2
  ring

theorem Majorant.mono (h : Majorant u γ M s T Z) (hr : 0 < r)
    (hε : 0 < ε) (b : Angular) : MonotoneOn (liftLevel b s r ε Z) (Icc s T) := by
  intro y hy t ht he
  rw [h.step r hy ht he]
  have hβ := b.second_pos
  have hp := integral_nonneg_of_ae (h.restrict hy.1 ht.2).nonneg
  exact le_mul_of_one_le_right (by unfold liftLevel; positivity)
    (Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg (by positivity) hp)
      (mul_nonneg hε.le (sub_nonneg.mpr he))))

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
