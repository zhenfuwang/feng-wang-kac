import FengWangKac.BoltzmannHSLwlRadial

/-! # Sharp inverse-square bounds with random centers -/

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

variable {U : Configuration n → Velocity} {I B : ℝ}

theorem probe_estimate (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hf : ParticleFisherBound F I) (hu : ContDiff ℝ 1 U) (i : Fin n) (m : ℕ)
    (hb : ∀ V, ‖probe U i m V‖^2 ≤ particleDivergence (probe U i m) i V + B) :
    Integrable (fun V => ‖probe U i m V‖^2 * F V) ∧
      (∫ V, ‖probe U i m V‖^2 * F V) ≤ I^2 + 2*B*(∫ V,F V) := by
  obtain ⟨hc,hk⟩ := probe_regular hu i m
  let X := probe U i m
  have hj : Integrable (fun V => ‖X V‖^2 * F V) := hi.bdd_mul
    (hc.continuous.norm.pow _).aestronglyMeasurable
    ((KacFisherPropagation.compact_sq_norm hk).exists_bound_of_continuous
      (hc.continuous.norm.pow _))
  have hd := ParticleFisher.divergence_int hi ⟨X,hc,hk⟩ i
  have hh : (∫ V, ‖X V‖^2 * F V) ≤
      ∫ V, particleDivergence X i V * F V + B * F V := by
    refine integral_mono_ae hj (hd.add'' (hi.const_mul B)) ?_
    filter_upwards [hn] with V hV
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hb V) hV
  rw [integral_add hd (hi.const_mul B),integral_const_mul] at hh
  have hv := (le_abs_self _).trans (hf i X hc hk)
  have hz := sq_sqrt (integral_nonneg_of_ae
    (hn.mono fun V hV => mul_nonneg (sq_nonneg ‖X V‖) hV))
  refine ⟨hj,?_⟩
  linarith only [hh,hv,hz,sq_nonneg (√(∫ V, ‖X V‖^2 * F V) - I)]

/-- Sharp Hardy inequality for a center determined by the other labels.
The center may track the velocity of another particle or any smooth function
of the other velocities. -/
theorem hardy (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hf : ParticleFisherBound F I) (hu : ContDiff ℝ 1 U) (he : Independent i U) :
    Integrable (fun V => (‖V i - U V‖^2)⁻¹ * F V) ∧
    (∫ V, (‖V i - U V‖^2)⁻¹ * F V) ≤ I^2 := by
  obtain ⟨B,_,hb⟩ := probe_bound hu he
  let X := fun m V => ‖probe U i m V‖^2 * F V
  have hx (m : ℕ) := probe_estimate hi hn hf hu i m (hb m)
  have hp (m : ℕ) : 0 ≤ᵐ[volume] X m :=
    hn.mono fun _ hv => mul_nonneg (sq_nonneg _) hv
  have ht : ∀ᵐ V ∂volume, Tendsto (fun m => X m V) atTop
      (𝓝 ((‖V i - U V‖^2)⁻¹ * F V)) := ae_of_all _ fun V => (probe_limit U i V).mul_const _
  have hd : Tendsto (fun m => I^2 + 2*(B*√(scale m))*(∫ V,F V)) atTop (𝓝 (I^2)) := by
    simpa only [scale,sqrt_zero,mul_zero,zero_mul,add_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.sqrt.const_mul B).const_mul 2).mul_const
        (∫ V,F V)).const_add (I^2)
  have hl : liminf (fun m => ENNReal.ofReal (∫ V, X m V)) atTop ≤ ENNReal.ofReal (I^2) := by
    refine le_trans (liminf_le_liminf (Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (hx m).2)) ?_
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hd).liminf_eq.le
  obtain ⟨hj,hj'⟩ := KacDiagonal.fatou_limit (fun m => (hx m).1) hp ht
    (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hj,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hj'.trans hl)⟩

theorem separated (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hf : ParticleFisherBound F I) (hij : i ≠ j) (v : Velocity) :
    Integrable (fun V => (‖V i - (V j + v)‖^2)⁻¹ * F V) ∧
    (∫ V, (‖V i - (V j + v)‖^2)⁻¹ * F V) ≤ I^2 := by
  exact hardy hi hn hf ((contDiff_apply ℝ Velocity j).add contDiff_const)
    (i := i) (U := fun V => V j + v) fun V u => by
      simp only [Function.update_of_ne hij.symm]

theorem at_center (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hf : ParticleFisherBound F I) (i : Fin n) (v : Velocity) :
    Integrable (fun V => (‖V i - v‖^2)⁻¹ * F V) ∧
    (∫ V, (‖V i - v‖^2)⁻¹ * F V) ≤ I^2 :=
  hardy hi hn hf (U := fun _ => v) (i := i) contDiff_const fun _ _ => rfl

end ParticleFI
end FengWangKac.Boltzmann
