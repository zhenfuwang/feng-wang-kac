import FengWangKac.BoltzmannHSUxChaos

/-! # Exponential transfer at intermediate particle scales -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

/-- All constant multiples of the prescribed scale are allowed in the exponent. -/
def Fast (size : ℕ → ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun n => (2:ℝ)^(k*size n) * a n) atTop (𝓝 0)

/-- The error is tested only at the chosen particle-dependent truncation levels. -/
def Affordable (size : ℕ → ℕ) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k →
    Tendsto (fun n => (2:ℝ)^(3*(k*size n)) * D (2*k*size n) n) atTop (𝓝 0)

theorem fading_scaled (K : ℝ) :
    Tendsto (fun m : ℕ => 2^m * 2^(2*m+1) *
      (2 * ((2*m:ℕ) * K * (1/4:ℝ)^(2*m)))) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (8*K)
  rw [zero_mul] at ht
  refine ht.congr (fun m => ?_)
  push_cast
  rw [pow_one,pow_succ, pow_mul, pow_mul, show (1/2:ℝ) = 2 * 2^2 * (1/4)^2 by norm_num,
    mul_pow,mul_pow]
  ring

theorem growth (hsz : Tendsto size atTop atTop) (hk : 0 < k₁) :
    Tendsto (fun n => k₁ * size n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hk) hsz

theorem small_step
    (hsz : Tendsto size atTop atTop)
    (h : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
      Chain (probeSeq n) J T (k * size n)
        (defect (k*size n) n + (k*size n:ℕ) * K * (1/4)^(k*size n)))
    (hd : Affordable size defect)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hc : J t - J s ≤ 1/2)
    (hp : Fast size (fun n => probeSeq n t)) :
    Fast size (fun n => probeSeq n s) := by
  intro k hk
  let m := fun n => k * size n
  let r := fun n => (2*k) * size n
  have hr (n) : r n = 2 * m n := Nat.mul_assoc _ _ _
  have ha := (hp (3*k) (by omega)).const_mul (2:ℝ)
  have hb := (hd k hk).const_mul (4:ℝ)
  have hc' := (fading_scaled K).comp (growth hsz hk)
  have hv := (ha.add hb).add hc'
  simp only [mul_zero, add_zero] at hv
  refine squeeze_zero' ?_ ?_ hv
  · filter_upwards [h k hk] with n hn
    exact mul_nonneg (by positivity) (hn.nonneg s ⟨hs,hst.trans ht⟩)
  filter_upwards [h (2*k) (by omega), (growth hsz (show 0 < 2*k by omega)).eventually
    (eventually_gt_atTop 0)] with n hn hn'
  have he : r n * (J t - J s) ≤ (r n:ℝ)/2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (r n)]
  have hu := (le_add_of_nonneg_right (a := probeSeq n s) (mul_nonneg (by norm_num :
    (0:ℝ) ≤ 2) hn.defect)).trans (hn.iterate hn' hs hst ht (r n) he)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^(k*size n))).trans ?_
  change (2:ℝ)^(m n) * (2^(r n+1) * (probeSeq n t + 2 *
    (defect (r n) n + (r n:ℝ) * K * (1/4)^(r n)))) ≤
      2 * (2^(3*k*size n) * probeSeq n t) +
      4 * (2^(3*m n) * defect (r n) n) +
      2^(m n) * 2^(2*m n+1) * (2 * ((2*m n:ℕ) * K * (1/4)^(2*m n)))
  rw [hr, Nat.mul_assoc 3 k]
  change _ ≤ 2 * (2^(3 * m n) * probeSeq n t) + _ + _
  rw [show 3 * m n = m n + 2 * m n by omega, pow_add, pow_succ]
  exact le_of_eq (by ring)

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
