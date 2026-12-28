import FengWangKac.BoltzmannContinuationDerivative

/-! # Polynomial moment bounds independent of the stopping time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

def step (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) :=
  |slopeCost b γ n (Fisher.cubicCap f) (moment 2 f)|

def cap (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ) : ℕ → ℝ
  | 0 => moment 2 f
  | n+1 => moment (2*(n+2)) f + step b γ f n * cap b γ f T n * T

theorem cap_nonneg (b : Angular) (γ : ℝ) (hf : PositiveDensity f)
    (hT : 0 ≤ T) (n : ℕ) : 0 ≤ cap b γ f T n := by
  induction n with
  | zero => exact moment_nonneg hf _
  | succ n ih =>
    rw [cap]
    exact add_nonneg (moment_nonneg hf _) (mul_nonneg (mul_nonneg (abs_nonneg _) ih) hT)

theorem increment (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : t ∈ Icc 0 τ) (n : ℕ) (hK : ∀ s ∈ Icc 0 τ, moment (2*(n+1)) (u s) ≤ K) :
    moment (2*(n+2)) (u t) ≤ moment (2*(n+2)) (u 0) + step b γ (u 0) n * K * t := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,mul_zero,add_zero]
  have hn : 0 < n+2 := by omega
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun r => moment (2*(n+2)) (u r))
    (fun r => rate b γ (n+2) (u r)) hp
    ((moment_continuous hn hu).mono (Icc_subset_Icc_right ht.2))
    (fun r hr => moment_derivative hn hu hb.folded hγ ⟨hr.1,hr.2.trans_le ht.2⟩)
  have hs' : s ∈ Icc 0 τ := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hf := (hu.slice s hs').density
  have hh := (initial_rate hu hb hγ hg hd hs' n).trans
    (mul_le_mul (le_abs_self _) (hK s hs') (moment_nonneg hf _) (abs_nonneg _))
  rw [he,sub_zero,div_le_iff₀ hp] at hh
  exact (sub_le_iff_le_add.mp hh).trans_eq (add_comm _ _)

theorem moments (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : τ ≤ T) (n : ℕ) :
    ∀ t ∈ Icc 0 τ, moment (2*(n+1)) (u t) ≤ cap b γ (u 0) T n := by
  induction n with
  | zero =>
    intro t ht
    exact (energy_conserved (hu.slice _ ht) hu.initial (LongTime.moments hu hb.folded hγ ht)).le
  | succ n ih =>
    intro t ht
    refine (increment hu hb hγ hg hd ht n ih).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.2.trans hT)
      (mul_nonneg (abs_nonneg _) (cap_nonneg b γ hu.initial.density (hu.time.trans hT) n)))

end Continuation

end FengWangKac.Boltzmann
