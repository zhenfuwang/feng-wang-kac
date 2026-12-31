import FengWangKac.BoltzmannHSEbuExterior

/-! # Complement of the sharp exterior in the contact identity -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
def remainder (b : Angular) (γ X K A L κ r : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  f w * reaction b γ X ψ f x w - κ * reserve b (K*r) X ψ f x w -
    gate X x * (∫ v, masked b L A r γ ψ f x x (v,w))

theorem remainder_int (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hs : Separation K A L r)
    (κ : ℝ) (x : Velocity) :
    Integrable (remainder b γ X K A L κ r ψ f x) := by
  have hi := reaction_int hg hγ hf hp x
  have hj := (reserve_int hg hp hf.basic hs.radius X x).const_mul κ
  have he := (masked_int hg hγ hf hp L A x x).integral_prod_right
  exact (hi.sub hj).sub (he.const_mul _)

theorem remainder_near (hs : Separation K A L r) (hw : w ∈ closedBall x (L*r))
    (b : Angular) (γ X κ : ℝ) (ψ f : Velocity → ℝ) :
    remainder b γ X K A L κ r ψ f x w = f w * reaction b γ X ψ f x w := by
  have hd : ‖x-w‖ ≤ L*r := by rwa [mem_closedBall,dist_comm,dist_eq_norm] at hw
  rw [remainder,reserve_zero hs hw]
  simp only [masked_eq,pulse_zero hd,mul_zero,integral_zero,sub_zero]

theorem remainder_far (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hw : L*r < ‖x-w‖)
    (K A κ : ℝ) :
    remainder b γ X K A L κ r ψ f x w =
      f w * partialRate (minor b (A*r/‖x-w‖)) γ X ψ f x w -
        κ * reserve b (K*r) X ψ f x w := by
  have he : (∫ v, masked b L A r γ ψ f x x (v,w)) =
      f w * (∫ v, f v * portion (major b (A*r/‖x-w‖)) γ ψ x (v,w)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [masked_eq,pulse_eq hw]
    ring
  rw [remainder,split_reaction hg hγ hf hp (A*r/‖x-w‖),he,partialRate,partialRate]
  ring

theorem remainder_eq (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hs : Separation K A L r)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) (κ : ℝ) (x : Velocity) :
    (∫ w, remainder b γ X K A L κ r ψ f x w) =
      variation b γ X ψ f x - κ * (∫ w, reserve b (K*r) X ψ f x w) -
        gate X x * (∫ p, masked b L A r γ ψ f x x p) := by
  have ht := reaction_int hg hγ hf hp x
  have hj := (reserve_int hg hp hf.basic hs.radius X x).const_mul κ
  have he := masked_int hg hγ hf hp L A x x
  unfold remainder
  refine (integral_sub (ht.sub hj) (he.integral_prod_right.const_mul (gate X x))).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub ht hj,integral_const_mul,integral_const_mul,variation,
    reaction_formula hg hγ hf hp x hi]
  rw [← integral_prod_symm _ he]
  rfl

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
