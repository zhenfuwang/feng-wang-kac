import FengWangKac.BoltzmannRightPeakMaximum

/-! # A spatial gain at every time with finite right weak norm -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

/-- The bound may be arbitrarily large and depend on the starting time.
The witness controls only strictly later times. -/
def FiniteOnRight (A : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) :=
  ∃ ε > (0:ℝ), SmallOnRight A u s ε

theorem finite_gain (hl : S.Limit φ u) (P₂ : Powers γ ν₀ A)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 < 4*Λ) (hs : 0 ≤ s) (h : FiniteOnRight A u s) :
    ∃ L, CapMass.Growth (u s) 0 L (2+P₂.p) := by
  obtain ⟨ε,_,T,hT,Z₁,hh⟩ := h
  obtain ⟨T₀,ht,ht'⟩ := exists_between hT
  have hv := version_limit hl
  have hf : ∀ y ≥ 0, PositiveDensity (version S φ y) := fun _ hy => version_density hl hy
  have hm := hh.version_of hl hs
  have hi := action hv hf hg hd
  have h₀ := vanishing hv hf hb P₂ hi hm hs hT ht'
  obtain ⟨L,hL⟩ := RightPeak.maximum hv hf P₂ hb (hm.shorter ht'.le) hs ht h₀
  exact ⟨L,RightPeak.congr hL (version_eq hl hs)⟩

theorem finite_obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 < 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : ¬ FiniteOnRight (-γ-2) u T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  intro h
  obtain ⟨K,hK⟩ := finite_gain hl P₂ hb hg hd ht.1.le h
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd.le rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn (hK.trace hl ht.1.le (by linarith) (by linarith only [P₂.gain]) n)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
