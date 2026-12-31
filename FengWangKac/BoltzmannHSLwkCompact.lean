import FengWangKac.BoltzmannHSLwkTaper

/-! # Compact approximation at fixed positive shift -/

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

variable {I : ℝ}

theorem Majorized.truncate (hf : Majorized F I) (m : ℕ) : Core (taper n m * F) :=
  ⟨(taper_regular n m).mul hf.regular,(taper_compact n m).mul_right,
    fun V => mul_nonneg (taper_range m V).1 (hf.pos V)⟩

private theorem shifted_product {p c : ℝ} (hp : 0 ≤ p) (hc : c ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (v w : Velocity) :
    ‖c • v + p • w‖^2 / (a+c*p) ≤ 2 * (‖v‖^2/(a+p)) + (2*p^2/a)*‖w‖^2 := by
  have hp' := add_pos_of_pos_of_nonneg ha hp
  have hq := add_pos_of_pos_of_nonneg ha (mul_nonneg hc.1 hp)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c • v) (p • w)) 2
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hc.1,Real.norm_of_nonneg hp] at hs
  have hu : ‖c • v + p • w‖^2 ≤ 2*c^2*‖v‖^2 + 2*p^2*‖w‖^2 := by
    linarith only [hs,sq_nonneg (c*‖v‖-p*‖w‖)]
  refine (div_le_div_of_nonneg_right hu hq.le).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ hq hp']
    have h₁ : c^2 ≤ c := by rw [sq]; exact mul_le_of_le_one_right hc.1 hc.2
    have h₂ : c^2*(a+p) ≤ a+c*p := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left ha.le (h₁.trans hc.2))
        (mul_le_mul_of_nonneg_right h₁ hp)
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖v‖)]
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ha (le_add_of_nonneg_right (mul_nonneg hc.1 hp))

theorem taper_density (hf : Majorized F I) (ha : 0 < a) (m : ℕ) (V : Configuration n) :
    density a (taper n m * F) V ≤
      2 * density a F V + (2*(F V)^2/a) * blockSum (taper n m) V := by
  simp only [density,blockSum,Pi.mul_apply,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [particleGradient_mul ((taper_regular n m).differentiable (by norm_num) V)
    (hf.regular.differentiable (by norm_num) V)]
  exact shifted_product (hf.pos V) (taper_range m V) ha _ _

theorem Majorized.information_le (hf : Majorized F I) (ha : 0 < a) :
    information a F ≤ n*I := by
  obtain ⟨J,hj,hb,hc⟩ := hf.cost a ha
  have hi : Integrable (density a F) := by
    refine hj.mono (density_continuous hf.regular hf.pos ha).aestronglyMeasurable
      (ae_of_all _ fun V => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ density a F V from div_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg ha.le (hf.pos V)))]
    exact (hc V).trans (le_abs_self _)
  exact (integral_mono hi hj hc).trans hb

theorem Majorized.information_limit (hf : Majorized F I) (ha : 0 < a) :
    Tendsto (fun m => information a (taper n m * F)) atTop (𝓝 (information a F)) := by
  obtain ⟨J,hj,_,hc⟩ := hf.cost a ha
  obtain ⟨K,hK⟩ := taper_bound n
  have hi := (hj.const_mul 2).add'' (((hf.mem.integrable_sq.const_mul 2).div_const a).mul_const K)
  refine tendsto_integral_of_dominated_convergence _
    (fun m => ((hf.truncate m).integrable ha).aestronglyMeasurable) hi ?_ ?_
  · intro m
    filter_upwards with V
    rw [Real.norm_of_nonneg (show 0 ≤ density a (taper n m * F) V from div_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg ha.le ((hf.truncate m).pos V)))]
    exact (taper_density hf ha m V).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hc V) (by norm_num))
      (mul_le_mul_of_nonneg_left (hK m V) (by positivity)))
  filter_upwards with V
  exact tendsto_const_nhds.congr' ((taper_density_eventually hf.regular a V).mono fun _ hh => hh.symm)

theorem Majorized.controlled (hf : Majorized F I) : Controlled (hf.mem.toLp F) I := by
  intro a K ha hK
  have ht : Tendsto (fun m => (hf.truncate m).state) atTop (𝓝 (hf.mem.toLp F)) := by
    refine state_approx hf.mem (fun m => (hf.truncate m).mem)
      (fun m V => ⟨(hf.truncate m).pos V,mul_le_of_le_one_left (hf.pos V) (taper_range m V).2⟩) ?_
    filter_upwards with V
    filter_upwards [taper_eventually V] with m hm
    rw [Pi.mul_apply,hm,one_mul]
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [(hf.information_limit ha).eventually
    (gt_mem_nhds ((hf.information_le ha).trans_lt hK))] with m hm
  exact subset_closure ⟨_,hf.truncate m,rfl,hm⟩

end ParticleFI
end FengWangKac.Boltzmann
