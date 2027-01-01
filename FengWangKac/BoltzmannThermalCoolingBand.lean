import FengWangKac.BoltzmannThermalCoolingMass

/-! # Choosing the angular band and excluding return at high velocities -/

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

theorem band (hν : 0 < ν₀) :
    ∃ j₀ : ℕ, ∀ R D : ℝ, 0 < D → ∃ U, SharpPeak.Band ν₀ R U j₀ ∧ 4 ≤ D*U^ν₀ := by
  obtain ⟨i,hi⟩ := exists_nat_gt (3/ν₀)
  refine ⟨i+1,fun R D hD => ?_⟩
  obtain ⟨U,⟨ha,hb⟩,hc⟩ := (((eventually_ge_atTop (2:ℝ)).and
    (eventually_ge_atTop (Morrey.span R))).and
    ((tendsto_rpow_atTop hν).eventually (eventually_ge_atTop (4/D)))).exists
  refine ⟨U,⟨hν,ha,hb,by omega,?_⟩,(div_le_iff₀' hD).mp hc⟩
  push_cast
  linarith only [(div_lt_iff₀ hν).mp hi,hν]

theorem small_return (hw : SharpPeak.Band ν₀ R U j₀) (hR : 0 < R)
    (hP : 3 < P) (hk : 0 < k₀)
    (hn : n = j₀*3*(n₀+1)) (ha : 0 < α) (hh : α ≤ (3-3/P-α)*n₀)
    (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hf : LogSlice f c C a A L) (hd : Decay f P X)
    (hm : Expected volume (Relaxation.weight n f) B) (hv : 1 ≤ f v)
    (he : 64*R*U^3*factor n B X*(f v)^(-k₀*α) ≤ 1*(f v)^(1-3*k₀)) :
    let r := (f v)^(-k₀)/(U*bracket v^j₀)
    64*R*Morrey.mass v (Morrey.span R*bracket v*r) f ≤ f v*r^3 := by
  intro r
  have hb := bracket_pos v
  have hu := hw.pos
  have hy := hf.density.pos v
  have hs := zero_lt_one.trans_le (Morrey.span_one hR)
  have hr : 0 < r := by unfold r; positivity
  have ht := (hw.geometry (bracket_ge_one v) hv hk).2
  have ht' := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hv (neg_nonpos.mpr hk.le))
  have hj := zero_lt_one.trans_le hX
  have hp : 0 < P := by linarith only [hP]
  have hh' := weighted_mass hf hp hj hd hB hm hn hh v (by positivity) ht'
  have hf' : 0 ≤ factor n B X := by unfold factor; positivity
  have h₁ := hh'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ht ha.le) hf')
  rw [← Real.rpow_mul hy.le] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 64*R*U^3 by positivity)
  rw [one_mul,show 1-3*k₀ = 1 + (-k₀)*↑(3:ℕ) by push_cast; ring,Real.rpow_add hy,
    Real.rpow_one,Real.rpow_mul_natCast hy.le] at he
  unfold r
  rw [div_pow,← mul_div_assoc (f v),le_div_iff₀ (by positivity),mul_pow,← pow_mul]
  linarith only [he,h₂]

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
