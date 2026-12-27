import FengWangKac.BoltzmannTiltTouch

/-! # Relative increments of one or two affected edges -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

def Varies (C x y : ℝ) := |y - x| ≤ C * x

namespace Varies

theorem add (h : Varies C a b) (h' : Varies C r s) : Varies C (a+r) (b+s) := by
  rw [Varies,show b+s-(a+r) = b-a+(s-r) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem scale (h : Varies C a b) (hk : 0 ≤ K) : Varies C (K*a) (K*b) := by
  rw [Varies,← mul_sub,abs_mul,abs_of_nonneg hk,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h hk

theorem right (h : Varies C a b) (hk : 0 ≤ K) : Varies C (a*K) (b*K) := by
  rw [mul_comm a,mul_comm b]
  exact h.scale hk

theorem sum {ι : Type*} {f g : ι → ℝ} (I : Finset ι) (h : ∀ i ∈ I, Varies C (f i) (g i)) :
    Varies C (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  rw [Varies,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem mono (h : Varies C a b) (ha : 0 ≤ a) (he : C ≤ K) : Varies K a b :=
  le_trans h (mul_le_mul_of_nonneg_right he ha)

end Varies

def jointSum (Q : Pair → ℝ) (p : Pair) (v : Velocity) := Q (p.1,v) + Q (p.2,v)

def jointProduct (Q : Pair → ℝ) (p : Pair) (v w : Velocity) :=
  Q (p.1,v) * Q (p.2,w) + Q (p.2,v) * Q (p.1,w)

/-- The three possibilities are one shared edge, one external edge, or
two disjoint edges with different external endpoints. -/
structure Motion (Q : Pair → ℝ) (p q : Pair) (C : ℝ) : Prop where
  shared : Varies C (Q p + Q p.swap) (Q q + Q q.swap)
  one : ∀ v, Varies C (jointSum Q p v) (jointSum Q q v)
  two : ∀ v w, Varies C (jointProduct Q p v w) (jointProduct Q q v w)

theorem Motion.weighted (h : Motion Q p₁ p₂ C) (ht : 0 ≤ τ) (n : ℕ) :
    Motion (weightedPair n τ Q) p₁ p₂ C := by
  have hf := factor_nonneg n ht
  refine ⟨?_,fun v => ?_,fun v w => ?_⟩
  · simp only [weightedPair,← mul_add]
    exact h.shared.scale hf
  · simpa only [weightedPair,jointSum,mul_add] using (h.one v).scale hf
  have he (p : Pair) : jointProduct (weightedPair n τ Q) p v w =
      (factor n τ)^2 * jointProduct Q p v w := by unfold jointProduct weightedPair; ring
  rw [he,he]
  exact (h.two v w).scale (sq_nonneg _)

end Tilt

end Matching

end FengWangKac.Boltzmann
