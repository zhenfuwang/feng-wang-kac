import FengWangKac.BoltzmannHSLwkInvariant
import FengWangKac.BoltzmannLongCompact

/-! # Semigroup property and time-monotonicity of distributional Fisher bounds -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open LongTime

theorem compose_flow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : Form E) (s t : ℝ) (x : E) :
    A.flow (t+s) x = A.flow t (A.flow s x) := by
  have hc := ((Commute.refl (-A.op)).smul_left t).smul_right s
  rw [Form.flow,add_smul,NormedSpace.exp_add_of_commute hc]
  rfl

theorem compose (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (x : State n) :
    evolution hn hb hγ (t+s) x = evolution hn hb hγ t (evolution hn hb hγ s x) := by
  let S := regularized hn hb hγ
  let y := evolution hn hb hγ s x
  have h₁ := strong_limit hn hb hγ (add_nonneg ht hs) x
  have h₂ := strong_limit hn hb hγ ht y
  have h₃ := strong_limit hn hb hγ hs x
  have h : Tendsto (fun ε => (S ε).flow (t+s) x - (S ε).flow t y)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun ε => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp h₃)
    rw [compose_flow,← map_sub]
    exact (S ε).contraction ht _
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) h)

variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

/-- An arbitrary proved bound, even a strict improvement over the initial one,
is inherited by every later slice of the particle family. -/
theorem later (hf : LogSlice f₀ c C₀ a A₀ L) (hb : First b) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap b Λ) (hd : γ^2 ≤ 4*Λ) (hI : 0 ≤ I)
    (hs : 0 ≤ s) (hst : s ≤ t) (h : ParticleFisherBound (particles hf hb.folded hγ n s) I) :
    ParticleFisherBound (particles hf hb.folded hγ n t) I := by
  by_cases hn : 2 ≤ n
  · simp only [particles,dif_pos hn,GaussianDatum.solution] at h ⊢
    have hl := hf.datum.law hn hb.folded hγ.nonpos hs
    have hu := invariant hn hb hγ.nonpos hg hd hl.integrable
      (hl.bounds.mono fun _ hw => hw.1) hl.symmetric hI h (sub_nonneg.mpr hst)
    rw [GaussianDatum.solution,← compose hn hb.folded hγ.nonpos (sub_nonneg.mpr hst) hs,
      sub_add_cancel] at hu
    exact hu
  · simpa only [particles,dif_neg hn] using h

end ParticleFI
end FengWangKac.Boltzmann
