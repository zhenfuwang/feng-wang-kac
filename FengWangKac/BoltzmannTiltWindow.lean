import FengWangKac.BoltzmannTiltDrift
import FengWangKac.BoltzmannEntropyLipschitz

/-! # Time control of the matching statistic up to half occupation -/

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

structure Window (n : ℕ) (L t : ℝ) : Prop where
  time : 0 ≤ t
  forward : 0 ≤ speed n L
  half : speed n L * t ≤ 1/2

theorem Window.mem (hw : Window n L t) (hr : r ∈ Icc (0:ℝ) t) :
    speed n L * r ∈ Icc (0:ℝ) (1/2) :=
  ⟨mul_nonneg hw.forward hr.1,(mul_le_mul_of_nonneg_left hr.2 hw.forward).trans hw.half⟩

theorem Window.lt (hw : Window n L t) (hr : r ∈ Icc (0:ℝ) t) :
    speed n L * r ∈ Ico (0:ℝ) 1 :=
  ⟨(hw.mem hr).1, (hw.mem hr).2.trans_lt (by norm_num)⟩

theorem change_zero (Q : Pair → ℝ) (X : Configuration n) : logChange Q 0 X = 0 := by
  have he : bulk Q 0 Finset.univ X = 1 := by
    unfold bulk partition
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro M _ hm
      obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hm
      exact Finset.prod_eq_zero he (by simp [edgeWeights,weightedPair,factor])
    · exact fun he => False.elim (he (empty_mem _))
  simp [logChange,he]

namespace Law
variable (h : Law f Q)
include h

theorem change_test (ht : 0 ≤ τ) (n : ℕ) : Test (logChange (n := n) Q τ) :=
  (Test.const ((n:ℝ)*τ/2+n*log (1-τ))).add (h.correction_test n ht)

theorem growth_bounded (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc (0:ℝ) (1/2), ∀ X : Configuration n, |growth Q τ X| ≤ B := by
  obtain ⟨M,hM⟩ := h.test.bound
  let U := pairs (fun _ _ : Fin n => 4*M)
  refine ⟨3*n + 3*(n:ℝ)⁻¹*|U|,by positivity,fun τ ht X => ?_⟩
  have ha : 1/2 ≤ 1-τ := by linarith only [ht.2]
  have hp : 0 < 1-τ := by linarith
  have hu : pairs (birth Q τ X) ≤ |U| := by
    refine le_trans ?_ (le_abs_self U)
    refine pairs_mono fun i j _ => ?_
    have hq := h.nonneg (X i,X j)
    have hq' := (le_abs_self _).trans (hM (X i,X j))
    have hm : 0 ≤ M := hq.trans hq'
    rw [birth,div_le_iff₀ (by positivity : 0 < (1-τ)^2)]
    exact (mul_le_of_le_one_right hq (h.freePair_bounds ht.1 X i j).2).trans
      (hq'.trans (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 2) hm]))
  have hs : slope n τ ≤ 3*(n:ℝ)⁻¹ := by
    unfold slope
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have he : 2*τ/(1-τ) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [ht.2])
    linarith only [he]
  have hj : (n:ℝ)/(1-τ) ≤ 2*n := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]
  rw [growth]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)/2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)/(1-τ))]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_mul,abs_of_nonneg (h.birth_sum_nonneg ht.1 X),
    abs_of_nonneg (show 0 ≤ slope n τ by have := ht.1; unfold slope; positivity)]
  exact mul_le_mul hs hu (h.birth_sum_nonneg ht.1 X) (by positivity)

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
