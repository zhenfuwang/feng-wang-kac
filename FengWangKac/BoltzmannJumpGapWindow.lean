import FengWangKac.BoltzmannJumpGapSmallAngles

/-! # Uniform angular cost in the retained kinetic region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def scaleUp (γ : ℝ) (m : ℕ) := (m:ℝ) / ((m:ℝ)+2)^γ
def observation (b : Angular) (γ : ℝ) (m : ℕ) :=
  window b γ (width m) (m+1)
def excluded (b : Angular) (γ : ℝ) (m : ℕ) :=
  fee b γ (width m) (m+1) (scaleUp γ m)

theorem scaleUp_nn (γ : ℝ) (m : ℕ) : 0 ≤ scaleUp γ m := by
  unfold scaleUp
  positivity

theorem amount (hγ : VerySoft γ) (hr : 0 < speed p)
    (hR : energy p ≤ (m:ℝ)+1) : (m:ℝ) ≤ scaleUp γ m * (speed p)^γ := by
  have hp : speed p ≤ (m:ℝ)+2 := by
    linarith only [speed_sq p,sq_nonneg (speed p-1),hR]
  have hh := Real.rpow_le_rpow_of_nonpos hr hp hγ.nonpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (scaleUp_nn γ m))
  rw [scaleUp,div_mul_cancel₀ _ (by positivity)]

theorem excluded_le (hγ : VerySoft γ) (b : Angular)
    (hr : width m ≤ speed p) (hR : energy p ≤ (m:ℝ)+1) (σ : Direction) :
    excluded b γ m (p,σ) ≤ missed b m (dot (incoming p) σ) := by
  let z := (p,σ)
  have hh := (width_pos m).trans_le hr
  by_cases hc : |cosine p σ| ≤ cos (width m)
  · have hx : window b γ (width m) (m+1) z +
        backRate b γ (width m) (m+1) z =
        2 * (speed p ^ γ * unfolded b (cosine p σ)) := by
      have hf : cosine p (-σ) ≤ cos (width m) := by
        change dot (incoming p) (-σ) ≤ cos (width m)
        rw [dot_flip]
        exact (neg_le_abs (cosine p σ)).trans hc
      have h₁ := (le_abs_self _).trans hc
      rw [backRate_eq]
      simp only [PairLimit.window,Rate.below_eq,z,before,flipDirection,if_pos hR,cutoff_eq,
        h₁,hf,hr,or_true,and_self,if_true,full_eq hh.ne']
      change _ + speed p ^ γ * b (dot (incoming p) (-σ)) =
        2 * (speed p ^ γ * symmetric b (dot (incoming p) σ))
      rw [dot_flip,symmetric]
      unfold dot cosine
      ring
    change max 0 (1-scaleUp γ m * (window b γ (width m) (m+1) z +
      backRate b γ (width m) (m+1) z)) ≤ missed b m (cosine p σ)
    rw [hx,missed,if_pos hc]
    refine max_le (Relaxation.omitted_range _ _ _).1 ?_
    unfold Relaxation.omitted
    apply sub_le_sub_left
    refine (min_le_right _ _).trans ?_
    have hu := mul_le_mul_of_nonneg_right (amount hγ hh hR) ((unfolded b).nonneg (cosine p σ))
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ((unfolded b).nonneg (cosine p σ))]
  · change _ ≤ missed b m (cosine p σ)
    rw [missed,if_neg hc]
    exact fee_bound_one _ _ _ _ (scaleUp_nn _ _) _

theorem excluded_bounded (b : Angular) (γ : ℝ) (m : ℕ) :
    (excluded b γ m).pair.Bounded (surface.real univ) :=
  fee_bounded _ _ _ _ (scaleUp_nn _ _)

theorem frequency_interior (hγ : VerySoft γ) (b : Angular)
    (hr : width m ≤ speed p) (hR : energy p ≤ (m:ℝ)+1) :
    (excluded b γ m).pair.frequency p ≤ deficit b m :=
  (integral_mono ((excluded_bounded b γ m).integrable p)
    (missed_int b m (incoming p)) (excluded_le hγ b hr hR)).trans_eq
      (angular_integral (missed b m) (incoming p) pole)

end Late
end FengWangKac.Boltzmann
