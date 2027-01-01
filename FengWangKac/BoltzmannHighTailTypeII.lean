import FengWangKac.BoltzmannHighTailWeak

/-! # Type II blow-up of high superlevel volumes in every weak space above the loss index -/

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

theorem choose (b : Angular) (hγ : VerySoft γ) (hp : 1 < p₀*index γ) (K L : ℝ) :
    ∃ C > (0:ℝ), L ≤ C ∧ coeff (index γ) p₀*(C^(1-p₀*index γ)*K^(index γ)) ≤
      threshold b/factor γ := by
  have ht : Tendsto (fun C : ℝ => C^(1-p₀*index γ)) atTop (𝓝 0) := by
    rw [show 1-p₀*index γ = -(p₀*index γ-1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hp)
  have hh := (ht.mul_const (K^(index γ))).const_mul (coeff (index γ) p₀)
  rw [zero_mul,mul_zero] at hh
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop L).and
    (hh.eventually (ge_mem_nhds (div_pos (threshold_pos b) (factor_pos hγ)))))).exists

theorem Weak.small (he : γ+2 = -A) (hγ : VerySoft γ) (hC : 0 < C) (hr : 0 < r)
    (hK : 0 < K) (hp : 1 < p₀*index γ)
    (hh : coeff (index γ) p₀*(C^(1-p₀*index γ)*K^(index γ)) ≤ threshold b/factor γ)
    (h : Weak f p₀ (C/r) (K*r^(3-p₀))) :
    Lorentz f (index γ) (C/r) (threshold b/factor γ/r^A) := by
  intro n
  have hu := h.lorentz (div_pos hC hr) (index_mem hγ).1 hp n
  rw [scaling he hC hr hK,Real.rpow_neg hr.le] at hu
  rw [div_eq_mul_inv _ (r^A)]
  exact hu.trans (mul_le_mul_of_nonneg_right hh (by positivity))

/-- The same time can be tested at any prescribed Type I cutoff L.
Both the excess factor K and the cutoff coefficient L are arbitrary. -/
theorem weak_blowup (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hp : 1 < p₀*index γ) (hK : 0 < K) (L : ℝ) :
    ∃ d > (0:ℝ), ∀ s ∈ Ioo (T-d) T, ∃ M > (0:ℝ),
      L/(T-s)^A⁻¹ ≤ M ∧ K*(T-s)^((3-p₀)/A) < M^p₀*volume.real {v | M < u s v} := by
  obtain ⟨C,hC,hL,hc'⟩ := choose b S.soft hp K L
  obtain ⟨d,hd,hh⟩ := endpoint hl hb P₂ hc hT h hC
  refine ⟨min d T,lt_min hd hT,fun s hs => ?_⟩
  have hs' : 0 ≤ s := by linarith only [hs.1,min_le_right d T]
  have hu := hh s ⟨by linarith only [hs.1,min_le_left d T],hs.2⟩
  let r := (T-s)^A⁻¹
  have ht := sub_pos.mpr hs.2
  have hr : 0 < r := by unfold r; positivity
  have he : r^A = T-s := Real.rpow_inv_rpow ht.le P₂.pos.ne'
  have hw : ¬ Weak (u s) p₀ (C/r) (K*r^(3-p₀)) := by
    intro hw
    have hz := hw.small P₂.kinetic S.soft hC hr hK hp hc'
    rw [he] at hz
    exact hu hz
  unfold Weak at hw
  push Not at hw
  obtain ⟨M,hM,hm⟩ := hw
  refine ⟨M,(div_pos hC hr).trans_le hM,(div_le_div_of_nonneg_right hL hr.le).trans hM,?_⟩
  rw [← size_volume (hl.density _ hs'),div_eq_inv_mul (3-p₀),Real.rpow_mul ht.le]
  exact hm

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
