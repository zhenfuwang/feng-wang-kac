import FengWangKac.BoltzmannHighTailPropagation

/-! # Concentration of the endpoint high-density profile in every backward cone -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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

def threshold (b : Angular) := log 2 / (8*b.betaTwo)

theorem threshold_pos (b : Angular) : 0 < threshold b := by
  have hβ := b.second_pos
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem fits (b : Angular) (hr : 0 < r) (ht : T-s ≤ r^A) :
    2*b.betaTwo*((T-s)*(threshold b*r^(-A))+(T-s)*(threshold b*r^(-A))) < log 2 := by
  have hβ := b.second_pos
  have hp := threshold_pos b
  have hh : (T-s)*(threshold b*r^(-A)) ≤ threshold b := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ threshold b*r^(-A))).trans_eq ?_
    rw [Real.rpow_neg hr.le]
    field_simp
  have he : 8*b.betaTwo*threshold b = log 2 :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hβ.le,he,Real.log_pos (by norm_num : (1:ℝ) < 2)]

/-- A fixed positive fraction of the reciprocal duration must be carried
by levels beyond any fixed multiple of the Type I height. -/
theorem cone (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hC : 0 < C) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ s ∈ Ico (0:ℝ) T, T-s ≤ r^A →
      ¬ Profile (u s) γ (C/r) (threshold b*r^(-A)) := by
  obtain ⟨r₀,hr₀,hh⟩ := LeftPeak.loss hl hb P₂ hT.le one_pos
    (show 0 < 2*C by positivity) (threshold_pos b)
  refine ⟨r₀,hr₀,fun r hr s hs ht hx => ?_⟩
  let Z := fun _ : ℝ => threshold b*r^(-A)
  have hp := hr.1
  have hβ := threshold_pos b
  have hz : CappedLoss.Majorant u γ (2*(C/r)) s T Z := by
    refine ⟨integrable_const _,ae_of_all _ (fun _ => by unfold Z; positivity),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [← mul_div_assoc]
    exact hh r hr y ⟨hs.1.trans hy.1.le,hy.2⟩ ((sub_le_sub_left hy.1.le T).trans
      (ht.trans_eq (one_mul _).symm))
  refine h (regular hl hb hc.le hs (by positivity) hz hx ?_)
  unfold Z
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs.2.le]
  exact fits b hp ht

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ s ∈ Ioo (T-d) T, ∃ n : ℕ,
      threshold b < (T-s)*bill (u s) γ (C/(T-s)^A⁻¹) n := by
  obtain ⟨r₀,hr₀,hh⟩ := cone hl hb P₂ hc hT h hC
  have hA := P₂.pos
  refine ⟨min T (r₀^A),by positivity,fun s hs => ?_⟩
  have ht : 0 ≤ s := by linarith only [hs.1,min_le_left T (r₀^A)]
  have hd : T-s < r₀^A := by linarith only [hs.1,min_le_right T (r₀^A)]
  let r := (T-s)^A⁻¹
  have hp := sub_pos.mpr hs.2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < r₀ := (Real.rpow_lt_rpow hp.le hd (inv_pos.mpr hA)).trans_eq
    (Real.rpow_rpow_inv hr₀.le hA.ne')
  have he : r^A = T-s := Real.rpow_inv_rpow hp.le hA.ne'
  have hu := hh r ⟨hr,hr'⟩ s ⟨ht,hs.2⟩ he.ge
  unfold Profile at hu
  push Not at hu
  obtain ⟨n,hn⟩ := hu
  rw [Real.rpow_neg hr.le,he,← div_eq_mul_inv,div_lt_iff₀' hp] at hn
  exact ⟨n,hn⟩

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
