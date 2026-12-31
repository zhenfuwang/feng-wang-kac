import FengWangKac.BoltzmannIntegralLossGlobal

/-! # A superlevel flux bound using only the potential of the clipped density -/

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

def Bound (f : Velocity → ℝ) (γ M K : ℝ) : Prop :=
  ∀ x, Expected volume (fun v => ‖v-x‖^γ*min (f v) M) K

theorem Bound.lower (h : Bound f γ M K) (hf : Density f) (ha : 0 < a)
    (hm : a ≤ M) : Bound f γ a K := by
  intro x
  have hf' := hf.measurable
  exact (h x).mono (by fun_prop) (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (le_min (hf.nonneg _) ha.le)) fun v => mul_le_mul_of_nonneg_left
      (min_le_min_left _ hm) (Real.rpow_nonneg (norm_nonneg _) _)

theorem pairs (h : Bound f γ M K) (hK : 0 ≤ K)
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hd : ∀ v, g v ≤ f v)
    (hb : ∀ v, g v ≤ M) (hm : Measurable ψ) (hp : ∀ v, 0 ≤ ψ v) (hy : Integrable ψ) :
    Expected volume (weightedPair γ ψ g) (K*(∫ v, ψ v)) := by
  have hh : Expected volume ψ (∫ v, ψ v) := ⟨hy,le_rfl⟩
  refine Fisher.Temporal.joint (by unfold weightedPair; fun_prop)
    (fun p => mul_nonneg (hp _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _)))
    (hh.scale hK) (ae_of_all _ fun v => ?_)
  have hv : Expected volume (fun w => ‖w-v‖^γ*g w) K :=
    (h v).mono (by fun_prop)
      (fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _))
      fun w => mul_le_mul_of_nonneg_left (le_min (hd _) (hb _))
        (Real.rpow_nonneg (norm_nonneg _) _)
  rw [mul_comm]
  exact hv.scale (hp v)

theorem incoming (hf : Density f) (hK : 0 ≤ K) (h : Bound f γ M K)
    (hM : 0 < M) :
    Expected volume (weightedPair γ (gate M f) f)
      (M⁻¹ * (K * (M*Superlevel.size M f + tail M f))) := by
  have hm := hf.measurable
  have hg := gate_meas hm M
  have hu := gate_int hf hM
  have he := excess_int hf hM.le
  have h₁ := (pairs h hK (hm.min measurable_const)
    (fun v => le_min (hf.nonneg _) hM.le) (fun _ => min_le_left _ _)
    (fun _ => min_le_right _ _) hg (fun _ => (gate_mem _ _ _).1) hu).scale hM.le
  have h₂ := Fisher.Temporal.reverse (pairs h hK (measurable_const.mul hg)
    (fun v => mul_nonneg hM.le (gate_mem M f v).1) (gate_low hf M)
    (fun v => mul_le_of_le_one_right hM.le (gate_mem _ _ _).2)
    (show Measurable (Superlevel.excess M f) by unfold Superlevel.excess; fun_prop) (excess_nn M f) he)
  refine (((h₁.add h₂).scale (inv_pos.mpr hM).le).mono (by fun_prop)
    (fun p => mul_nonneg (gate_mem _ _ _).1
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _))) ?_).trans ?_
  · rintro ⟨v,w⟩
    simp only [weightedPair,Prod.swap_prod_mk,norm_sub_rev v w]
    apply le_of_eq
    field_simp
    linear_combination gate M f v * ‖w-v‖^γ * (excess_id f M w).symm
  unfold Superlevel.size tail
  exact le_of_eq (by ring)

theorem estimate (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hM : 0 < M) (hK : 0 ≤ K) (h : Bound f γ M K)
    (hi : Integrable (difference f) (full b γ).law) :
    (∫ v, gate M f v * flux b γ f v) ≤
      2*b.betaTwo*K * (M * Superlevel.size M f + tail M f) := by
  have hj := load_bound hf γ (incoming hf hK h hM)
  refine le_of_tendsto (gate_limit hf hb hi M) ?_
  filter_upwards [eventually_good_cut hb] with ε hε
  have hu := cutoff_transfer hi (difference_meas hf.measurable) (angle_le b γ ε)
  refine (Superlevel.cutoff_bound hf hγ (angleCut_folded hb ε) hε.cutoff hM hu hj.integrable).trans ?_
  have hx := mul_le_mul_of_nonneg_left hj.le hM.le
  rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at hx
  have hh := Angular.beta_mono (angleCut_le b ε)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh zero_le_two) hx
    (mul_nonneg hM.le (amount_nn hf _ _)) (mul_nonneg zero_le_two b.second_pos.le)).trans_eq ?_
  ring

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
