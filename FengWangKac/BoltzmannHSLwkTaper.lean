import FengWangKac.BoltzmannHSLwkMollified

/-! # Smooth particle cutoffs at increasing radii -/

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

def bump (n : ℕ) : ContDiffBump (0 : Configuration n) := ⟨1,2,by norm_num,by norm_num⟩

def scale (m : ℕ) := 1 / ((m:ℝ)+1)

def taper (n m : ℕ) (V : Configuration n) :=
  bump n (scale m • V)

theorem taper_regular (n m : ℕ) : ContDiff ℝ 2 (taper n m) :=
  (bump n).contDiff.comp (contDiff_const.smul contDiff_id)

theorem taper_compact (n m : ℕ) : HasCompactSupport (taper n m) :=
  (bump n).hasCompactSupport.comp_smul (c := scale m) (by unfold scale; positivity)

theorem taper_range (m : ℕ) (V : Configuration n) : taper n m V ∈ Icc 0 1 :=
  ⟨(bump n).nonneg,(bump n).le_one⟩

theorem taper_eventually (V : Configuration n) :
    ∀ᶠ m in atTop, taper n m V = 1 := by
  have h : Tendsto (fun m => scale m • V) atTop (𝓝 (0:Configuration n)) := by
    simpa only [scale,zero_smul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const V
  filter_upwards [h.eventually (Metric.closedBall_mem_nhds (0:Configuration n)
    (bump n).rIn_pos)] with m hm
  exact (bump n).one_of_mem_closedBall hm

theorem gradient_dilate (hf : Differentiable ℝ F) (v : ℝ) (i : Fin n)
    (V : Configuration n) :
    particleGradient (fun W => F (v • W)) i V = v • particleGradient F i (v • V) := by
  let d : Configuration n →L[ℝ] Configuration n := v • ContinuousLinearMap.id ℝ _
  change particleGradient (F ∘ d) i V = v • particleGradient F i (d V)
  have hd := d.differentiable V
  ext k
  rw [PiLp.smul_apply,particleGradient_apply ((hf (d V)).comp V hd),
    particleGradient_apply (hf (d V)),fderiv_comp V (hf (d V)) hd,d.fderiv,
    ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ F (d V)).map_smul v _

theorem taper_bound (n : ℕ) :
    ∃ K, ∀ m V, blockSum (taper n m) V ≤ K := by
  have hf : ContDiff ℝ 2 (bump n) := (bump n).contDiff
  have hd := hf.differentiable (by norm_num)
  choose B hb using fun i =>
    (compact_particleGradient hd (bump n).hasCompactSupport i).exists_bound_of_continuous
      (block_continuous hf i)
  refine ⟨∑ i, B i ^ 2,fun m V => Finset.sum_le_sum fun i _ => ?_⟩
  unfold taper
  rw [gradient_dilate hd, norm_smul]
  refine pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (hb i _)) 2
  have hp : 0 ≤ scale m := by unfold scale; positivity
  rw [Real.norm_of_nonneg hp]
  unfold scale
  exact div_le_one_of_le₀ (by simp) (by positivity)

theorem taper_density_eventually (hf : ContDiff ℝ 2 F) (a : ℝ) (V : Configuration n) :
    ∀ᶠ m in atTop, density a (taper n m * F) V = density a F V := by
  filter_upwards [taper_eventually V] with m hm
  have h : IsLocalMax (taper n m) V :=
    Eventually.of_forall fun W => (taper_range m W).2.trans_eq hm.symm
  have hd := (taper_regular n m).differentiable (by norm_num) V
  have he (i) : particleGradient (taper n m * F) i V = particleGradient F i V := by
    rw [particleGradient_mul hd (hf.differentiable (by norm_num) V),hm,one_smul,
      particleGradient_eq hd,h.fderiv_eq_zero]
    simp
  simp only [density,blockSum,he,Pi.mul_apply,hm,one_mul]

end ParticleFI
end FengWangKac.Boltzmann
