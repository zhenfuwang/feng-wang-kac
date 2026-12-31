import FengWangKac.BoltzmannHSLkDerivative

/-! # Exact cancellation of the damping derivative and a bounded time primitive -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def clockRate (b : Angular) := b.betaTwo / 800

theorem clockRate_pos (b : Angular) : 0 < clockRate b :=
  div_pos b.second_pos (by norm_num)

def correction (b : Angular) (T R t : ℝ) := 400 * R / (1 + remaining (clockRate b) T t)

theorem correction_has (b : Angular) (ht : t ≤ T) (R : ℝ) :
    HasDerivAt (correction b T R)
      (b.betaTwo / 2 * R / (1 + remaining (clockRate b) T t) ^ 2) t := by
  have hs := remaining_nonneg (clockRate_pos b).le ht
  have hd : HasDerivAt (remaining (clockRate b) T) (-(clockRate b)) t := by
    simpa [remaining] using ((hasDerivAt_id' t).const_sub T).const_mul (clockRate b)
  convert (hasDerivAt_const t (400 * R)).fun_div (hd.const_add 1) (by positivity) using 1
  unfold clockRate
  ring

theorem response_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (hα : VerySoft α) (hB : Expected volume (fun w => f w ^ 3) B)
    (hM : moment 2 f ≤ M) (hη : 0 < η) (hK : 1 ≤ K)
    (hsmall : 2 * η * (M + radialCost α B) ≤ 1 / 200)
    (hq : ∀ r ≥ 0, 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K) :
    response n (clockRate b) s b γ f ≤
      b.betaTwo / 2 * (residual n (K + 1) η * M) / (1 + s) ^ 2 := by
  exact (add_le_add (growth_mean hf (clockRate_pos b).le hs n).le
    (production hf hb hγ hs hα hB hM hη hK hsmall hq)).trans_eq (by unfold clockRate; ring)

theorem barrier (hu : LogSolution b γ u τ c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : T ∈ Icc 0 τ) (hR : 0 ≤ R)
    (h : ∀ t ∈ Ioo 0 T, response n (clockRate b) (remaining (clockRate b) T t) b γ (u t) ≤
      b.betaTwo / 2 * R / (1 + remaining (clockRate b) T t) ^ 2) :
    moment (2 * (n + 6)) (u T) ≤ moment (2 * (n + 6)) (u 0) + 400 * R := by
  let G := fun t => timed n (clockRate b) T u t - correction b T R t
  have ht₀ := left_mem_Icc.mpr ht.1
  have ht₁ := right_mem_Icc.mpr ht.1
  have hd (t : ℝ) (ht' : t ∈ Ioo 0 T) : HasDerivAt G
      (response n (clockRate b) (remaining (clockRate b) T t) b γ (u t) -
        b.betaTwo / 2 * R / (1 + remaining (clockRate b) T t) ^ 2) t :=
    (timed_derivative hu hb hγ (clockRate_pos b).le ht.2 ht' n).fun_sub
      (correction_has b ht'.2.le R)
  have hg : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (timed_continuous hu (clockRate_pos b).le ht.2 n).sub
        (fun t ht' => (correction_has b ht'.2 R).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht' => (hd t ht').differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht'
    rw [(hd t ht').deriv]
    exact sub_nonpos.mpr (h t ht')
  have he := hg ht₀ ht₁ ht.1
  have hl := initial hu.initial (clockRate_pos b).le ht.1 n
  have hp : 0 ≤ correction b T R 0 := by
    have hs := remaining_nonneg (clockRate_pos b).le ht.1
    unfold correction
    positivity
  have hc : correction b T R T = 400 * R := by simp [correction, remaining]
  unfold G at he
  rw [terminal, hc] at he
  linarith only [he,hl,hp]

end Continuation.Uniform
end FengWangKac.Boltzmann
