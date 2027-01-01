import FengWangKac.BoltzmannSharpPeakInverse
import FengWangKac.BoltzmannThermalCoolingDrift

/-! # A quantitative time barrier for the reciprocal peak -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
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
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem inverse (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ha : 0 < α) (hM : 0 < M) (ht : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, ∀ w, (∀ z, u t z ≤ u t w) → M ≤ u t w →
      softQ b γ (u t) w ≤ -(u t w)^(1+α)) (v : Velocity) :
    min (M^(-α)) (α/2*T) ≤ (u T v)^(-α) := by
  let d := min (M^(-α)/T) (α/2)
  have hd' : 0 < d := by unfold d; positivity
  let H := fun t => d*t
  have h₁ (t) (ht' : t ∈ Icc 0 T) : H t ≤ M^(-α) :=
    (mul_le_mul_of_nonneg_left ht'.2 hd'.le).trans ((le_div_iff₀ ht).mp (min_le_left _ _))
  have hc : ContinuousOn H (Icc 0 T) := continuousOn_const.mul continuousOn_id
  have h₂ : H T = min (M^(-α)) (α/2*T) := by
    unfold H d
    rw [min_mul_of_nonneg _ _ ht.le,div_mul_cancel₀ _ ht.ne']
  rw [← h₂]
  by_contra! he
  let F := fun t v => (u t v)^(-α) - H t
  have hf (t) (ht : t ∈ Icc 0 T) := (hu.slice t ht).density.pos
  have hg : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    ((joint hu).rpow_const (p := -α) (fun y hy => Or.inl (hf y.1 hy.1 y.2).ne')).sub
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T)
          from fun _ hy => hy.1))
  have h₀ (w) : 0 ≤ F 0 w := by
    simp only [F,H,mul_zero,sub_zero]
    exact Real.rpow_nonneg (hu.initial.density.pos _).le _
  have hT := right_mem_Icc.mpr hu.time
  obtain ⟨s,hs,w,_,hm⟩ := negative_minimum hg h₀ (Late.far hu ha h₁) hT (sub_neg.mpr he)
  have hs' := Ioc_subset_Icc_self hs
  have hx := hf s hs' w
  have hm' (y) : u s y ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx (hf s hs' y) (neg_neg_of_pos ha)).mp
      ((sub_le_sub_iff_right (H s)).mp (hm s hs' y))
  have hh : M ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx hM (neg_neg_of_pos ha)).mp
      ((sub_nonpos.mp ((hm T hT v).trans (sub_nonpos.mpr he.le))).trans (h₁ s hs'))
  have hj : HasDerivWithinAt H d (Icc 0 T) s := by
    simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_mul d
  have ht' := (time_within hu hb hγ hs' w).rpow_const (p := -α) (Or.inl hx.ne')
  have hm₀ := Decay.derivative_at_minimum (P := fun r => F r w) hs.1 hs.2
    (ht'.sub hj) (fun r hr => hm r hr w)
  have hi := Late.inverse_slope (d := 0) ha hx (by simpa using hd s hs' w hm' hh)
    (Y := softQ b γ (u s) w)
  linarith only [hi,hm₀,show d ≤ α/2 from min_le_right _ _]

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
