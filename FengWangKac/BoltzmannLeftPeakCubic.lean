import FengWangKac.BoltzmannRadialTracePersistence
import FengWangKac.BoltzmannCappedLossPropagation
import FengWangKac.BoltzmannBackwardVolume

/-! # Vanishing of the quadratic mass ratio at a single cubic slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}

theorem discard (hf : Density f) (hi : Integrable (fun v => f v ^ 3)) (hε : 0 < ε) :
    ∃ K > (0:ℝ), Expected volume ({v | K < f v}.indicator fun v => f v ^ 3) ε := by
  let F := fun n : ℕ => {v | (n:ℝ) < f v}.indicator (fun v => f v ^ 3)
  have hn (n : ℕ) : Integrable (F n) := hi.indicator (measurableSet_lt measurable_const hf.measurable)
  have he : Tendsto (fun n => ∫ v, F n v) atTop (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v ^ 3‖)
      (Eventually.of_forall fun n => (hn n).aestronglyMeasurable) ?_ hi.norm ?_
    · exact Eventually.of_forall fun n => ae_of_all _ fun v => norm_indicator_le_norm_self _ _
    refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f v))] with n hn'
    exact (indicator_of_notMem (not_lt.mpr hn' : v ∉ {w | (n:ℝ) < f w}) _).symm
  simp only [integral_zero] at he
  obtain ⟨n,hn',he'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (he.eventually (gt_mem_nhds hε))).exists
  exact ⟨n,by exact_mod_cast hn',hn n,le_of_lt he'⟩

theorem split_probe (hf : Density f) (hK : 0 < K) (hδ : 0 < δ) (hr : 0 < r)
    (h : Expected volume ({v | K < f v}.indicator fun v => f v ^ 3) ε) (x : Velocity) :
    Backward.average f x r ≤ (K+δ/r)*(r^3*Packets.radialMass 0)+(r^2/δ^2)*ε := by
  have he := ((Backward.volume_estimate hr x).scale (by positivity : 0 ≤ K+δ/r)).add
    (h.scale (by positivity : 0 ≤ r^2/δ^2))
  refine (integral_mono (Backward.average_int hr hf.integrable x) he.integrable ?_).trans he.le
  intro v
  have hp := (Backward.probe_pos x r v).le
  have hv := hf.nonneg v
  by_cases hk : f v ≤ K
  · simp only [Set.indicator,mem_setOf_eq,not_lt.mpr hk,↓reduceIte,mul_zero,add_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_right (by positivity))) hp
  simp only [Set.indicator,mem_setOf_eq,lt_of_not_ge hk,↓reduceIte]
  by_cases hd : f v ≤ δ/r
  · rw [mul_comm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (hd.trans (le_add_of_nonneg_left hK.le)) hp) (by positivity)
  have hu := (div_le_iff₀ hr).mp (le_of_not_ge hd)
  have hq := pow_le_pow_left₀ hδ.le hu 2
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_of_le_one_left hv
    (Backward.probe_le hr x v)).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hq hv).trans_eq (by ring)

theorem terminal_average (hf : Density f) (hi : Integrable (fun v => f v ^ 3)) (hc : 0 < c) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ x, Backward.average f x r ≤ c*r^2 := by
  let V := Packets.radialMass 0
  have hv : 0 ≤ V := Packets.radialMass_nonneg _
  let δ := c/4/(V+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hh⟩ := discard hf hi (show 0 < δ^2*(c/2) by positivity)
  refine ⟨δ/K,by positivity,fun r hr x => ?_⟩
  have hp := hr.1
  have hb := (lt_div_iff₀' hK).mp hr.2
  have hm : δ*V ≤ c/4 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  refine (split_probe hf hK hδ hp hh x).trans ?_
  change (K+δ/r)*(r^3*V)+r^2/δ^2*(δ^2*(c/2)) ≤ c*r^2
  have he : (K+δ/r)*(r^3*V)+r^2/δ^2*(δ^2*(c/2)) = ((K*r+δ)*V+c/2)*r^2 := by
    field_simp
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hb.le hv,hm]

/-- A fixed positive terminal slice always has a vanishing quadratic mass ratio
throughout every finite backward cone, even if that slice is singular. -/
theorem backward_mass (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hT : 0 ≤ T) (hH : 0 < H) (hc : 0 < c) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ t ∈ Icc (0:ℝ) T, T-t ≤ H*r^A →
      ∀ x, Morrey.mass x r (u t) ≤ c*r^2 := by
  let δ := c/exp 1/2
  have hd : 0 < δ := by unfold δ; positivity
  have hp := version_limit hl
  obtain ⟨d₀,h₀,he⟩ := terminal_average (hp.density _ hT) (hp.cubic hT).integrable hd
  obtain ⟨d₁,h₁,hh⟩ := RadialTrace.persist hp (fun _ hy => version_density hl hy)
    hb P₂ hT hH hd
  refine ⟨min d₀ d₁,lt_min h₀ h₁,fun r hr t ht hτ x => ?_⟩
  have hv := version_density hl ht.1
  have hm : Morrey.mass x r (u t) = Morrey.mass x r (version S φ t) := by
    apply integral_congr_ae
    exact (version_eq hl ht.1).symm.indicator
  rw [hm]
  have ha := hh r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_right _ _)⟩ t T ht.1 ht.2 le_rfl hτ x
  have hq := he r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_left _ _)⟩ x
  refine (Backward.mass_le hv hr.1 le_rfl x).trans ((mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add hq le_rfl)) (exp_pos _).le).trans_eq ?_)
  unfold δ
  field_simp
  ring

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
