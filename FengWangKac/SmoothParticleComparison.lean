import FengWangKac.SmoothParticleEstimate
import FengWangKac.SmoothParticleDemand
import FengWangKac.IteratedComparison
import FengWangKac.KacRoundTime

/-!
# Testing the regularized particle dissipation

Use the smooth estimate for the probability obtained by normalizing the
cutoff density. Its constants are chosen before the particle count, the
cutoffs, and the mollification scale. Only the error term involves the
upper bound of the particle density.
-/

noncomputable section
open MeasureTheory Real Set Filter FengWangKac.IteratedIntegral
open scoped ContDiff Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ}

def cost (F : ℝ → Configuration N → ℝ) (ψ : ℝ → ℝ) (m n : ℕ) (s : ℝ) :=
  ∫ V, localEntropyWeight ψ m V * dissipationDensity (roundMollify n (F s))
    (field (roundMollify n (F s))) V

def error (N : ℕ) (ψ : ℝ → ℝ) (m : ℕ) :=
  ∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff m) V

def drop (F : ℝ → Configuration N → ℝ) (ψ : ℝ → ℝ) (m n : ℕ) (s : ℝ) :=
  roundEntropyRate (localEntropyWeight ψ m) n (F s)

/-- The bound for an arbitrary smooth approximation, prior to specializing
to a radial convolution or taking limits. -/
def Estimate (G H K l L C c : ℝ) : Prop :=
  ∀ {N : ℕ}, 0 < N → ∀ {f : Velocity → ℝ}, GaussianProfile l L f →
  ContDiff ℝ (1 + 1) f → FluxBounds f G H →
  ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
  (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) →
  Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N →
  ∀ {u : Configuration N → ℝ} {U : ℝ}, ContDiff ℝ ∞ u → (∀ V, 0 < u V) →
  (∀ V, u V ≤ U) → ∀ m, 0 < mass (localEntropyWeight ψ m) u →
  ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
    demand f C c R (localEntropyWeight ψ m) u ≤
      (1 + δ) * (∫ V, localEntropyWeight ψ m V * dissipationDensity u (field u) V) +
        (4 / δ + 4) * U * error N ψ m

theorem estimate (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Estimate G H K l L C c := by
  obtain ⟨C,c,hC,hc,he⟩ := smooth_entropy_estimate G H K l L hK hl hL
  refine ⟨C,c,hC,hc,?_⟩
  intro N hn f hf hreg hfl ψ hψ hk hb hs u U hu hp hub m hm R hR δ hδ
  let χ := localEntropyWeight (N := N) ψ m
  let p := mass χ u
  let Q := localizedDensity χ u p
  have hQ : Function.support Q ⊆ lowEnergy K N := by
    intro V hv
    apply hs
    intro hz
    change ψ (energy V) = 0 at hz
    exact hv (by simp [Q,localizedDensity,χ,localEntropyWeight,hz])
  obtain ⟨hi,hbound⟩ := integrated_cost hn hδ hψ hk hb hu hp hub m hm
  have h := he hn f Q (score ψ (diagonalCutoff m) u) hf hreg hfl (localized_smooth hu hψ m p)
    (localized_nonneg hm hp hb m) (integral_localizedDensity hm rfl) hQ
    (score_mul (hu.differentiable (by simp)) hp ((diagonalCutoff_smooth m).differentiable (by simp))
      (hψ.differentiable (by simp)) (fun x hx => (hb x hx).1) _) hi R hR
  exact (mul_le_mul_of_nonneg_left h hm.le).trans hbound

theorem tested_zero {F : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (s : ℝ)
    (hp : ∀ n V, 0 < roundMollify n (F s) V) :
    Tested (cost F ψ) (error N ψ) s 0 := by
  intro δ hδ
  refine ⟨0,fun y hy => ?_⟩
  filter_upwards with m
  filter_upwards with n
  rw [zero_mul,add_zero]
  exact hy.le.trans (mul_nonneg (by positivity) (integral_nonneg fun V =>
    mul_nonneg (localEntropyWeight_range hb m V).1
      (div_nonneg (mul_nonneg (collisionForm_nonneg _ _) (hp n V).le) (Nat.cast_nonneg _))))

end FengWangKac.SmoothParticle
