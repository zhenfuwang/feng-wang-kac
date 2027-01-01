import FengWangKac.BoltzmannCriticalTailLayers

/-! # A critical threshold for joint superlevel volumes on the left of a time -/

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

theorem Light.small (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hT : 0 < T) (hP : 2 ≤ P) (ha : 0 < a) (hd : P-1 < 2*d)
    (hδ : 0 < δ) (h : Light u T P a (δ/8)) :
    Small u T P (a*d) δ := by
  have h₀ : 0 < d := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (3*P)
  obtain ⟨B,hB,hb'⟩ := UniformScore.cubic n hl hb
  have hs := BalanceTail.powers (show -2*d < 1-P by linarith) (by positivity : 0 < δ/4) B
  have hw := (tendsto_rpow_neg_atTop (mul_pos ha h₀)).eventually (gt_mem_nhds hT)
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [hs,hw,eventually_gt_atTop 0,eventually_ge_atTop m] with M h₁ h₂ hM hm'
  intro t ht U hU
  have ht' := (sub_nonneg.mpr h₂.le).trans ht.1.le
  refine ⟨outer_int (hl.density _ ht') hM U,finite_range (hl.density _ ht') hM hU hP hδ hn.le
    (hb' _ ht') hB.le h₁.le ?_⟩
  intro L hL
  have hl' := hM.trans_le hL.1
  have he : M^(-(a*d)) ≤ L^(-a) := by
    rw [show -(a*d) = d*(-a) by ring,Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow_of_nonpos hl' hL.2.le (neg_nonpos.mpr ha.le)
  exact hm L (hm'.trans hL.1) t ⟨(sub_le_sub_left he _).trans_lt ht.1,ht.2⟩ U hU

theorem light_of_local (h : LocallyBounded u T) (P : ℝ) (ha : 0 < a)
    (hδ : 0 < δ) : Light u T P a δ := by
  obtain ⟨d,hd,M,_,hm⟩ := h
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,
    (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hd)] with L hM hL hl
  intro t ht U hu
  have hx := one_pos.trans_le hu
  have hv := hm t (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hl,hd])
  have he : volume (region L U (u t)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hv)
    intro v h hh
    exact h.2.not_ge (hh.trans hM)
  rw [measureReal_def,he,ENNReal.toReal_zero]
  positivity

theorem volume_criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (ha : 0 < a) (hu : a*(P-1)/2 < P*ν₀/3) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ), Light u T P a δ ↔ LocallyBounded u T := by
  have hp : 2 ≤ P := by linarith only [he,mul_lt_mul_of_pos_left hc hP]
  obtain ⟨d,h₁,h₂⟩ := exists_between
    (show (P-1)/2 < P*ν₀/3/a from (lt_div_iff₀ ha).mpr (by linarith only [hu]))
  have hd : a*d < P*ν₀/3 := by rw [mul_comm]; exact (lt_div_iff₀ ha).mp h₂
  obtain ⟨δ,hδ,hh⟩ := criterion hl hb hc hP he (mul_pos ha (by linarith : 0 < d)) hd
  exact ⟨δ/8,by positivity,fun T ht => ⟨fun hh' => (hh T ht).mp
    (Light.small hl hb ht hp ha (by linarith) hδ hh'),
    fun hz => light_of_local hz P ha (by positivity)⟩⟩

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
