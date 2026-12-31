import FengWangKac.BoltzmannHSEawCylinder

/-! # Local cone growth up to any exponent below three -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

def Growth (u : ℝ → Velocity → ℝ) (X ν₀ α t M : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ a ∈ Icc 0 t, t-r^ν₀ ≤ a → mass X u r a ≤ M*r^α

namespace Setup

variable {H₀ : Setup u ν₀ X t}

theorem Choice.iterate (h : H₀.Choice α K k R) (hα : α ∈ Ioo (0:ℝ) 3)
    (hB : H₀.B ≤ M) (hD : 4*H₀.levy k ≤ M) (hM : (R^α)⁻¹ ≤ M)
    (n : ℕ) (hr : 0 < r) (hn : R ≤ (8*K)^n*r) :
    Cylinder u X ν₀ α t k r M := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact h.base hα.1 hn hM
  | succ n ih =>
    rcases le_total R r with hr' | hr'
    · exact h.base hα.1 hr' hM
    have hK := h.broad
    rw [pow_succ,mul_assoc] at hn
    exact h.propagate hα ⟨hr,hr'⟩ hB hD (ih (by positivity) hn)

variable (H₀ : Setup u ν₀ X t)

include H₀ in
theorem growth (hα : α ∈ Ioo (0:ℝ) 3) (C : ℝ) :
    ∃ M ≥ C, Growth u X ν₀ α t M := by
  obtain ⟨K,k,R,hc⟩ := H₀.choice hα.2
  let M := max (max C H₀.B) (max (4*H₀.levy k) (R^α)⁻¹)
  have hB : H₀.B ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hD : 4*H₀.levy k ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : (R^α)⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro r hr a ha haa
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by linarith [hc.broad] : 1 < 8*K)
  refine hc.iterate hα hB hD hM n hr ((div_lt_iff₀ hr).mp hn).le a ha ?_
  exact le_trans (sub_le_sub_left (le_mul_of_one_le_left (by positivity) hc.window) _) haa

end Setup

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
