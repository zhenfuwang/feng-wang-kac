import FengWangKac.BoltzmannWeakCurvature
import FengWangKac.BoltzmannMirrorIntegral

/-! # Taylor expansion of a two-particle profile along a momentum-preserving displacement -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def productFlux (H : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  product H H (outgoing p σ) - product H H p

def productLinear (H : Velocity → ℝ) (p : Pair) : Velocity →L[ℝ] ℝ :=
  H p.2 • fderiv ℝ H p.1 - H p.1 • fderiv ℝ H p.2

theorem TestBound.increment (h : TestBound H L) (v w : Velocity) :
    |H v - H w| ≤ L*‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by norm_num) z) (fun z _ => h.first z)
    (mem_univ w) (mem_univ v)

theorem TestBound.product_linear (h : TestBound H L) (p : Pair) :
    ‖productLinear H p‖ ≤ 2*L^2*speed p := by
  have hh : Curvature H L := h.second
  have he : productLinear H p =
      H p.2 • (fderiv ℝ H p.1 - fderiv ℝ H p.2) +
      (H p.2 - H p.1) • fderiv ℝ H p.2 := by
    rw [productLinear,smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_sub_rev (H p.2),Real.norm_eq_abs (H p.1-H p.2)]
  refine (add_le_add (mul_le_mul (h.value _) (hh.first h.smooth p.1 p.2)
    (norm_nonneg _) h.nonneg) (mul_le_mul (h.increment p.1 p.2) (h.first _)
      (norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _)))).trans_eq ?_
  unfold speed relative
  ring

theorem TestBound.product_remainder (h : TestBound H L) (p : Pair) (σ : Direction) :
    |productFlux H p σ - productLinear H p (shift p σ)| ≤ 3*L^2*‖shift p σ‖^2 := by
  let z := shift p σ
  let v := p.1
  let w := p.2
  have h₁ := h.remainder v z
  have h₂ := h.remainder w (-z)
  rw [map_neg,norm_neg] at h₂
  have h₃ := h.increment (v+z) v
  have h₄ := h.increment (w + -z) w
  rw [add_sub_cancel_left] at h₃
  rw [add_sub_cancel_left,norm_neg] at h₄
  have hl (x : Velocity) : |H x| ≤ L := (Real.norm_eq_abs _).symm.trans_le (h.value _)
  have he : productFlux H p σ - productLinear H p (shift p σ) =
      H w * (H (v+z) - H v - fderiv ℝ H v z) +
      H v * (H (w + -z) - H w - -(fderiv ℝ H w z)) +
      (H (v+z)-H v)*(H (w + -z)-H w) := by
    simp only [productFlux,productLinear,outgoing_shift,product,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,v,w,z]
    rw [sub_eq_add_neg p.2]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul (hl w) h₁ (abs_nonneg _) h.nonneg)
    (mul_le_mul (hl v) h₂ (abs_nonneg _) h.nonneg))
    (mul_le_mul h₃ h₄ (abs_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _)))).trans_eq ?_
  unfold z
  ring

end FengWangKac.Boltzmann
