import FengWangKac.BoltzmannShellVariance

/-! # The localized centered statistic on sparse configurations -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def sparseCost (a m L B : ℝ) :=
  (1+quadraticConstant)/(pairScale (localizedFactor a m L B)/2)

theorem sparseCost_pos (ha : 0 < a) (hL : 0 < L) (m B : ℝ) : 0 < sparseCost a m L B :=
  div_pos (by unfold quadraticConstant; positivity)
    (half_pos (pairScale_pos (localizedFactor_nonneg ha hL _ _)))

theorem perParticle_abs_meas {J : Pair → ℝ} (hJ : Measurable J) :
    Measurable (fun V : Configuration n => |perParticle J V|) := by
  simp only [perParticle,abs_mul]
  exact measurable_const.mul (stat_abs_meas hJ n n)

theorem SoftPart.sparse_statistic_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      ((sparse (r^4) (r^10)).indicator (fun V => |perParticle (centered W f) V|))
      (sparseCost a m L b.betaTwo * r * entropyScale F f) := by
  have hn' : 0 < n := by omega
  have hpos : 0 < (n:ℝ) := by positivity
  let A := localizedFactor a m L b.betaTwo
  let s := pairScale A / 2
  have hp : 0 < s := half_pos (pairScale_pos
    (localizedFactor_nonneg hf.temperature hf.bound_pos _ _))
  obtain ⟨hc,hb,hv,hw⟩ := h.scaled_hypotheses_of_input hs hf hr.pos hr.small hn'
  have hm := sparse_measurable (n := n) (r^4) (r^10)
  have hq := localized_quadratic hc hn le_rfl hm (hf.sparse_prob hr hn' he)
    hb.integrable hb.le (fun V _ => hv V) hw
  have ht (V : Configuration n) :
      s/r * (n * |perParticle (centered W f) V|) =
        s * |stat n (fun p => r⁻¹ * centered W f p) V| := by
    rw [perParticle,abs_mul,abs_of_pos (inv_pos.mpr hpos),mul_inv_cancel_left₀ hpos.ne',
      ← scaled_stat hr.pos,← mul_assoc,div_mul_cancel₀ _ hr.pos.ne']
  rw [show sparseCost a m L b.betaTwo * r = (1+quadraticConstant)/(s/r) by
    change (1+quadraticConstant)/s*r = _
    rw [div_div_eq_mul_div _ s r,div_mul_eq_mul_div]]
  refine normalized_gibbs hn' hf.density hF (div_pos hp hr.pos) hm
    (perParticle_abs_meas (measurable_centered hf.density hf.continuous.measurable W))
    (fun _ => abs_nonneg _) (by unfold quadraticConstant; positivity) ?_
  simp_rw [ht]
  exact ⟨hq.1,hq.2⟩

theorem SoftPart.sparse_statistic (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      ((sparse (r^4) (r^10)).indicator (fun V => |perParticle (centered W f) V|))
      (sparseCost a m L b.betaTwo * r * entropyScale F f) :=
  SoftPart.sparse_statistic_of_input h hs (hf.shellInput h) hr hn he hF

end FengWangKac.Boltzmann
