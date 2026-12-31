import FengWangKac.BoltzmannHSEbeCross

/-! # Positive orders for the price of close partners -/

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


namespace Interior

def boxCost (B C G L α ν₀ r : ℝ) :=
  (64*L^2*G*(invCost B 2 (2*ν₀) + C*L^α) * (5120*L^3)) * r^(α*(1-ν₀)+ν₀-2)

def crossCost (C G L α ν₀ r : ℝ) :=
  (G*(5120*(16*L)^3)*(C*L^α)) * r^(α-2-ν₀)

def nearCost (B C G L α ν₀ r : ℝ) :=
  boxCost B C G L α ν₀ r + crossCost C G L α ν₀ r

theorem box_identity (hr : 0 < r) (B C G L α ν₀ Z : ℝ) :
    r^ν₀ * (64*L^2*G/r^2 * ((invCost B 2 (2*ν₀)+C*L^α)*r^(α*(1-ν₀)))) *
      (5120*L^3*Z) = boxCost B C G L α ν₀ r * Z := by
  rw [boxCost,Real.rpow_sub hr,Real.rpow_add hr,show r^(2:ℝ)=r^2 by norm_num]
  ring

theorem cross_identity (hr : 0 < r) (hγ : γ = -2-2*ν₀) (C G L α Z : ℝ) :
    r^ν₀ * (G*r^(γ+1)/r) * (5120*(16*L)^3*Z) * (C*L^α*r^α) =
      crossCost C G L α ν₀ r * Z := by
  rw [crossCost,show α-2-ν₀ = ν₀+(γ+1)-1+α by linarith]
  conv_rhs => rw [Real.rpow_add hr,Real.rpow_sub hr,Real.rpow_add hr,Real.rpow_one]
  ring

theorem near_small (ha : 2+ν₀ < α) (hh : 0 < α*(1-ν₀)+ν₀-2)
    (B C G L : ℝ) : LowerOrder (nearCost B C G L α ν₀) 0 :=
  (Power.small ⟨_,fun _ _ => rfl⟩ hh).add
    (Power.small ⟨_,fun _ _ => rfl⟩ (show 0 < α-2-ν₀ by linarith))

theorem split_box {V : Pair → ℝ} {E : Set Velocity} (hi : Integrable V) (hE : MeasurableSet E) :
    (∫ w in E, ∫ v, V (v,w)) = (∫ w in E, ∫ v in E, V (v,w)) +
      ∫ w in E, ∫ v in Eᶜ, V (v,w) := by
  rw [← integral_add (sub_prod hi E E).integral_prod_right
    (sub_prod hi Eᶜ E).integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hi.prod_left_ae] with w hw
  exact (integral_add_compl hE hw).symm

theorem near_split (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (L : ℝ) (x : Velocity) :
    r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w) =
      r^ν₀ * gate X x * (∫ w in closedBall x (L*r), ∫ v in closedBall x (L*r),
        tested b γ ψ f x (v,w)) +
      r^ν₀ * gate X x * (∫ w in closedBall x (L*r), ∫ v in (closedBall x (L*r))ᶜ,
        tested b γ ψ f x (v,w)) := by
  simp_rw [reaction_eq,integral_const_mul]
  rw [split_box (tested_int hb hγ hf hp x) measurableSet_closedBall]
  ring

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
