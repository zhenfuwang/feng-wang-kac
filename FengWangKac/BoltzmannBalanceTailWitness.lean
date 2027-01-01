import FengWangKac.BoltzmannBalanceTailPower

/-! # Quantitative concentration of high superlevel sets near every singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

theorem cubic (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) :
    M^3 * Superlevel.size M (u t) ≤ Fisher.cubicCap f := by
  rw [Superlevel.size,← integral_const_mul]
  have hf := hl.density t ht
  refine (integral_mono ((gate_int hf hM).const_mul _) (hl.cubic ht).integrable ?_).trans
    (hl.cubic ht).le
  intro v
  dsimp only [Superlevel.gate]
  split
  · next hh => rw [mul_one]; exact pow_le_pow_left₀ hM.le hh.le 3
  rw [mul_zero]
  exact pow_nonneg (hf.nonneg _) _

theorem below (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hP : 3 < P) (hM : 0 < M) (hH : 0 < H) (hC : 0 < C)
    (h : M ≤ C*H^(Q/(P-3))) :
    M^P*Superlevel.size M (u t) ≤ C^(P-3)*Fisher.cubicCap f*H^Q := by
  have he := sub_pos.mpr hP
  have hh := Real.rpow_le_rpow hM.le h he.le
  rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_mul hH.le,
    div_mul_cancel₀ _ he.ne'] at hh
  have hn := size_nn M (u t)
  have hw := mul_le_mul hh (cubic hl ht hM) (by positivity) (by positivity)
  rw [show M^P = M^(P-3)*M^3 by
    rw [← Real.rpow_natCast,← Real.rpow_add hM]
    push_cast
    rw [sub_add_cancel]]
  linarith only [hw]

theorem witness (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) (hT : 0 < T) (hs : ¬ LocallyBounded u T)
    (K : ℝ) (hL : 0 < L) (hC : 0 < C) :
    ∀ᶠ H : ℝ in atTop, ∀ s ∈ Ioo (T-L/H) T, ∃ M ≥ (1:ℝ),
      C*H^(Q/(P-3)) < M ∧ K*H^Q < M^P*volume.real {v | M < u s v} := by
  let B := max K (C^(P-3)*Fisher.cubicCap f)
  have hh := continuation hl hb hc hP hp hq hu (B*L^Q)
  have ht : Tendsto (fun H : ℝ => L/H) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [(tendsto_id.atTop_div_const hL).eventually hh,
    ht.eventually (gt_mem_nhds hT),eventually_gt_atTop 0] with H hH ht' hH'
  intro s ht₀
  have hx : 0 < s := by linarith only [ht₀.1,ht']
  have hw : ¬ HighTail.Weak (u s) P 1 (B*H^Q) := by
    intro hw
    have he : B*L^Q*(H/L)^Q = B*H^Q := by
      rw [Real.div_rpow hH'.le hL.le]
      field_simp
    simp only [id_eq,he] at hH
    refine hs (hH s hx hw T ⟨ht₀.2.le,?_⟩)
    rw [one_div,inv_div]
    linarith only [ht₀.1]
  unfold HighTail.Weak at hw
  push Not at hw
  obtain ⟨M,hM,he⟩ := hw
  refine ⟨M,hM,?_,?_⟩
  · by_contra! hm
    exact he.not_ge ((below hl hx.le hP (one_pos.trans_le hM) hH' hC hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  rw [← HighTail.size_volume (hl.density s hx.le)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) he

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
