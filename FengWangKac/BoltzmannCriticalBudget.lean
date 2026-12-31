import FengWangKac.BoltzmannCriticalBarrier
import FengWangKac.BoltzmannCriticalRelative

/-! # A uniform peak estimate from the integrated Fisher dissipation -/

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
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

def budget (d T : ℝ) (f : Velocity → ℝ) := d * (T + 2*Fisher.information f)

theorem budget_nonneg (hd : 0 < d) (hT : 0 < T) (f : Velocity → ℝ) : 0 ≤ budget d T f := by
  have hi : 0 ≤ Fisher.information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  unfold budget
  positivity

theorem Controlled.estimate (h : Controlled b γ f T m d) (hp : 0 < d)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : LogSolution b γ u τ c C a A L) (hT : τ ≤ T) (he : u 0 = f)
    (hU : 0 ≤ U) (hU' : m ≤ U) (hi : ∀ v, f v ≤ U) (v : Velocity) :
    u τ v ≤ exp (budget d T f) * U := by
  let F := fun r => Fisher.Center.diss b γ (u r)
  let J := fun t => d * (t + ∫ r in (0:ℝ)..t, F r)
  have hc : ContinuousOn F (Icc 0 τ) := Fisher.Center.diss_continuous hu hb.folded hγ
  have hj (t) (ht : t ∈ Icc 0 τ) : HasDerivWithinAt J (d*(1+F t)) (Icc 0 τ) t :=
    ((hasDerivWithinAt_id t (Icc 0 τ)).add (Fisher.Center.primitive hc ht)).const_mul d
  have hn (t) (ht : t ∈ Icc 0 τ) : 0 ≤ J t := by
    refine mul_nonneg hp.le (add_nonneg ht.1 (intervalIntegral.integral_nonneg ht.1 ?_))
    intro r hr
    exact Fisher.Center.diss_nonneg b γ (hu.slice _ ⟨hr.1,hr.2.trans ht.2⟩).density
  have ha := barrier hb.folded hγ hu hj (by simp [J]) hn (h hT he hu) hU hU'
    (by rwa [he]) (right_mem_Icc.mpr hu.time) v
  have hh := Fisher.Center.bound hu hb hγ hg hd (right_mem_Icc.mpr hu.time)
  rw [he] at hh
  exact ha.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hT hh) hp.le)) hU)

end Critical
end Continuation
end FengWangKac.Boltzmann
