import FengWangKac.BoltzmannHSEbsTokens

/-! # Normalized distant contribution to the signed complementary response -/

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
def residual (b : Angular) (L A r γ : ℝ) (f : Velocity → ℝ) (x h : Velocity) (p : Pair) :=
  f p.1*f p.2 * pulse b L A r ‖x-p.2‖ γ (cone r) x p.1 p.2 -
    f (p.1+h)*f (p.2+h) * pulse b L A r ‖x-(p.2+h)‖ γ (cone r) x p.1 p.2

def remoteCharge (ν₀ G r : ℝ) (f : Velocity → ℝ) (x h : Velocity) (p : Pair) :=
  r^ν₀ * (slabCost G 1 * r^2) * (reverseError x r f h p + directError x r f h p)

def remoteAllowance (ν₀ G r B M : ℝ) :=
  r^ν₀ * (slabCost G 1 * r^2) * ((√r+16*(B*(16*√r)))*(r*M) + (16*(B*(16*r)))*(r*M))

theorem remoteCharge_nn (hf : Density f) (hr : 0 < r) (hG : 1 ≤ G)
    (ν₀ : ℝ) (x h : Velocity) (p : Pair) :
    0 ≤ remoteCharge ν₀ G r f x h p := by
  have hi := slab_cost_nn hG le_rfl
  exact mul_nonneg (by positivity)
    (add_nonneg (reverseError_nn hf _ _ _ _) (directError_nn hf _ _ _ _))

theorem remoteCharge_expected (hs : Stock f ν₀ X B P M δ)
    (hr : 0 < r) (hG : 1 ≤ G) (hh : ‖h‖ ≤ r) (x : Velocity) :
    Expected volume (remoteCharge ν₀ G r f x h) (remoteAllowance ν₀ G r B M) := by
  have hi := slab_cost_nn hG le_rfl
  exact ((reverseError_expected hs hr hh x).add
    (directError_expected hs hr hh x)).scale (by positivity)

theorem remote_residual (hf : Density f)
    (hs : Switch K A L r ‖x-w‖ ‖x-(w+h)‖) (hb : Charges b ν₀ G)
    (hv : 1 ≤ ‖v-x‖) (hγ : γ ∈ Icc (-3:ℝ) (-2)) :
    r^ν₀ * |residual b L A r γ f x h (v,w)| ≤ remoteCharge ν₀ G r f x h (v,w) := by
  have hr := hs.positive
  have hp := probe_cone hr
  have ht := hs.dual hb hp hv hγ
  simp only [residual,← hs.far_pulse hb.folded hp hv γ,← sub_mul,abs_mul]
  rw [remoteCharge,mul_assoc (r^ν₀)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (together_bound hf h v w) (abs_nonneg _)).trans ?_
  rw [together,add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht.1
    (mul_nonneg (increment_nn f h v) (hf.nonneg w))) (mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (hf.nonneg (v+h)) (increment_nn f h w)))).trans_eq ?_
  unfold reverseError directError
  dsimp only
  ring

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
