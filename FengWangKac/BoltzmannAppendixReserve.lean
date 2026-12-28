import FengWangKac.BoltzmannAppendixTwoTransfers

/-! # An integrable majorant for both large and small relative speeds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

/-- The first summand is at least one in the unit ball of relative velocities. -/
def reserve (v : Velocity) (x : Spin) := 4 * tail 4 (partner 0 x) + tail 4 (partner v x)

theorem reserve_pos (v : Velocity) (x : Spin) : 0 < reserve v x :=
  add_pos (mul_pos (by norm_num) (tail_pos _ _)) (tail_pos _ _)

theorem reserve_le (v : Velocity) (x : Spin) : reserve v x ≤ 5 := by
  rw [reserve]
  linarith only [tail_one 4 (partner 0 x),tail_one 4 (partner v x)]

theorem tail_reserve (v : Velocity) (x : Spin) : tail 4 (partner v x) ≤ reserve v x :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (tail_pos _ _).le)

theorem reserve_int (hγ : VerySoft γ) (v : Velocity) : Integrable (reserve v) (spinLaw γ) := by
  have h : Input (tail 4) 1 :=
    ⟨tail_continuous _,fun _ => (tail_pos _ _).le,tail_one _,tail_int le_rfl⟩
  exact ((h.partner_int hγ 0).const_mul 4).add (h.partner_int hγ v)

theorem reserve_small (v : Velocity) (hx : z₀.1 ∈ Ioc (0:ℝ) 1) :
    1 ≤ reserve v z₀ := by
  refine le_add_of_le_of_nonneg ?_ (tail_pos _ _).le
  rw [tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos _) _),one_mul,
    show (4:ℕ) = 2*2 by decide,pow_mul,bracket_sq,partner,zero_sub,norm_neg,spoke_norm,sq_abs]
  have he : 1+z₀.1^2 ≤ 2 := by nlinarith only [hx.1,hx.2]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by norm_num)

theorem speed_tail (v : Velocity) (x : Spin) : x.1 * tail 4 (partner v x) ≤ bracket v := by
  have he : x.1 ≤ bracket v * bracket (partner v x) := by
    refine (le_abs_self _).trans ?_
    simpa only [partner,sub_sub_cancel,spoke_norm] using norm_sub_le_brackets v (partner v x)
  rw [tail,← div_eq_mul_inv,div_le_iff₀ (pow_pos (bracket_pos _) _)]
  exact he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one _) (by decide))
    (bracket_pos v).le)

theorem speed_reserve (v : Velocity) (x : Spin) : x.1 * reserve v x ≤ 5*bracket v := by
  have he := speed_tail 0 x
  rw [show bracket 0 = 1 by simp [bracket]] at he
  rw [reserve]
  linarith only [he,speed_tail v x,bracket_ge_one v]

theorem damped_of_reserve {P : RayField} (hm : 0 ≤ M)
    (h₀ : ∀ x : Spin, 0 < x.1 → |P (node v x)| ≤ M*reserve v x)
    (h₁ : ∀ x : Spin, 0 < x.1 → |P (node v x)| ≤ M*reserve v x*x.1) :
    Damped P v := by
  refine ⟨⟨M*5,fun x hx => (h₁ x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reserve_le _ _) hm) hx.le)⟩,M*(5*bracket v),fun x hx => ?_⟩
  rw [le_div_iff₀ hx,mul_comm _ x.1]
  exact (mul_le_mul_of_nonneg_left (h₀ x hx) hx.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (speed_reserve v x) hm)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
