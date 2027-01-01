import FengWangKac.BoltzmannHighTailSum

/-! # A scale-independent lower bound for the upper Lorentz tail near every singular time -/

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

/-- Reciprocal of the Lorentz index for the untruncated loss potential. -/
def index (γ : ℝ) := 1+γ/3

theorem index_mem (hγ : VerySoft γ) : index γ ∈ Ioo (0:ℝ) 1 := by
  unfold index
  constructor <;> linarith only [hγ.1,hγ.2]

def factor (γ : ℝ) := 2*(Morrey.price γ+1)*(2/(1-discount (index γ)))

theorem factor_pos (hγ : VerySoft γ) : 0 < factor γ := by
  have hn := Morrey.price_nonneg γ
  have hd := sub_pos.mpr (discount_lt (index_mem hγ))
  unfold factor
  positivity

theorem Lorentz.profile (h : Lorentz f (index γ) M X) (hf : Density f)
    (hγ : VerySoft γ) (hM : 0 < M) : Profile f γ M (factor γ*X) := by
  intro n
  have he := h.sum hf hM (index_mem hγ) n
  have hn := Morrey.price_nonneg γ
  have hu := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(Morrey.price γ+1))
  rw [← mul_assoc (2*(Morrey.price γ+1)) (2/_),Finset.mul_sum] at hu
  simp only [unitCost,index,show 1-(1+γ/3) = -γ/3 by ring] at hu
  exact hu

theorem endpoint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ s ∈ Ioo (T-d) T,
      ¬ Lorentz (u s) (index γ) (C/(T-s)^A⁻¹) (threshold b/factor γ/(T-s)) := by
  obtain ⟨d,hd,hh⟩ := singular hl hb P₂ hc hT h hC
  refine ⟨min d T,lt_min hd hT,fun s hs hx => ?_⟩
  have hs' : 0 ≤ s := by linarith only [hs.1,min_le_right d T]
  obtain ⟨n,hn⟩ := hh s ⟨by linarith only [hs.1,min_le_left d T],hs.2⟩
  have hp := sub_pos.mpr hs.2
  have hf := factor_pos S.soft
  have hu := hx.profile (hl.density s hs') S.soft (by positivity) n
  exact hn.not_ge ((mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by field_simp))

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
