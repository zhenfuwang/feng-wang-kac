import FengWangKac.BoltzmannHSEaxExponential

/-! # A consistent set of power scales for the signed probe -/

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

/-- The constants are exponents of the radius. The five error inequalities
correspond to the five summands in `Setup.fee_eq`. -/
structure Layout (ν₀ : ℝ) where
  δ : ℝ
  a : ℝ
  d : ℝ
  c : ℝ
  e : ℝ
  q : ℝ
  α : ℝ
  positive : 0 < δ
  angular : δ < a
  distant : a < d
  small : 1/2 < 1-d
  coarse : q < 1-δ
  gain : α ∈ Ioo (0:ℝ) 3
  suppress : δ*ν₀ < e
  time : 0 < ν₀-e
  coarser : q*ν₀ < ν₀-e
  wider : (1-d)*ν₀ < ν₀-e
  wide : 15*δ/4 < -e+a*ν₀
  freezing : 15*δ/4 < -e-5*a+d
  near : 15*δ/4 < -e-3*d+c*(1-ν₀)
  localized : 15*δ/4 < -e-3*d+c*(-1-2*ν₀)-d*(2+ν₀)+(1-d)*(α-(2+ν₀))
  taper : 15*δ/4 < -e-a+1/2
  levy : 3+δ/4 < -e+(3+ν₀)
  yield : 3+δ/4 ≤ 15*δ/4+q*α

def layout (hν : 0 < ν₀) (hu : ν₀ < 1/2) : Layout ν₀ := by
  let δ := ν₀^2/10^6
  have hh : 0 < ν₀^2 := by positivity
  have hc : 0 < ν₀^3 := by positivity
  have hz : 0 ≤ ν₀^4 := by positivity
  have h₂ := mul_lt_mul_of_pos_left hu hν
  have h₃ := mul_lt_mul_of_pos_left hu hh
  refine ⟨δ,ν₀/50000,ν₀/5000,ν₀/250,17/16*ν₀*δ,1-9*δ/8,3-δ/8,
    ?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try unfold δ
  all_goals linarith

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
