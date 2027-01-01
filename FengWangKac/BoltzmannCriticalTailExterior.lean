import FengWangKac.BoltzmannCriticalTailLight

/-! # Remote velocity regions cannot account for a critical concentration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

theorem volume_bound (hf : Density f) (hM : 0 < M) (U : ℝ) :
    M/2 * volume.real (region M U f) ≤ remainder (M/2) U f := by
  have hh : MeasurableSet (region M U f) :=
    (measurableSet_le measurable_const
      (show Measurable bracket by unfold bracket; fun_prop)).inter
      (measurableSet_lt measurable_const hf.measurable)
  rw [remainder,← mul_one (volume.real _),← smul_eq_mul (volume.real _) (1:ℝ),
    ← setIntegral_const,
    ← integral_indicator hh,← integral_const_mul]
  refine integral_mono ((region_int hf hM U).const_mul _) (outer_int hf (half_pos hM) U) ?_
  intro v
  dsimp only
  by_cases hu : U ≤ bracket v
  · rw [outer,indicator_of_mem (show v ∈ {v | U ≤ bracket v} from hu)]
    by_cases hv : M < f v
    · rw [indicator_of_mem (show v ∈ region M U f from ⟨hu,hv⟩),mul_one]
      exact le_trans (by linarith : M/2 ≤ f v-M/2) (le_max_left _ _)
    rw [indicator_of_notMem (show v ∉ region M U f from fun h => hv h.2),mul_zero]
    exact le_max_right _ _
  rw [indicator_of_notMem (show v ∉ region M U f from fun h => hu h.1),mul_zero,
    outer,indicator_of_notMem (show v ∉ {v | U ≤ bracket v} from hu)]

theorem cubic_volume (hf : Density f) (hM : 0 < M) (hU : 1 ≤ U)
    (hn : 3*P ≤ (n:ℝ)) (hc : Expected volume (fun v => bracket v^n*f v^3) B) :
    volume.real (region M U f) ≤ 8*B*U^(-(3*P))*M^(-3:ℝ) := by
  apply (mul_le_mul_iff_right₀ (half_pos hM)).mp
  refine ((volume_bound hf hM U).trans (remote hf (half_pos hM) hU hn hc)).trans_eq ?_
  rw [Real.rpow_neg (half_pos hM).le,Real.rpow_two,Real.rpow_neg hM.le,show M^(3:ℝ) = M^(3:ℕ) by norm_cast]
  field_simp
  ring

theorem remote_volume (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ t ≥ 0, ∀ U ≥ M^ε,
      volume.real (region M U (u t)) ≤ δ*U^(-(3*P))*M^(-P) := by
  obtain ⟨R,hr,hR⟩ := exists_gt (max 0 ((P-3)/ε)) |>.imp fun R h => max_lt_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (3*P+R)
  obtain ⟨B,hB,hb'⟩ := UniformScore.cubic n hl hb
  have hh := (div_lt_iff₀ hε).mp hR
  have he := BalanceTail.powers (show ε*(-R)+(-3) < -P by linarith) hδ (8*B)
  filter_upwards [he,eventually_ge_atTop 1] with M hm hM
  have h₀ := one_pos.trans_le hM
  intro t ht U hu
  have hU := (Real.one_le_rpow hM hε.le).trans hu
  have h₁ := one_pos.trans_le hU
  have h₂ := cubic_volume (P := (3*P+R)/3) (hl.density t ht) h₀ hU
    (by linarith only [hn]) (hb' t ht)
  rw [show -(3*((3*P+R)/3)) = -(3*P)+(-R) by ring,Real.rpow_add h₁] at h₂
  rw [Real.rpow_add h₀,Real.rpow_mul h₀.le] at hm
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < M^ε) hu (neg_nonpos.mpr hr.le)
  apply h₂.trans
  calc
    _ = U^(-(3*P))*(8*B*(U^(-R)*M^(-3:ℝ))) := by ring
    _ ≤ U^(-(3*P))*(8*B*((M^ε)^(-R)*M^(-3:ℝ))) := by gcongr
    _ ≤ U^(-(3*P))*(δ*M^(-P)) := by gcongr
    _ = _ := by ring

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
