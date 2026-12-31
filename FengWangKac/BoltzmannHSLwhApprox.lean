import FengWangKac.BoltzmannHSLwhMajorant

/-! # Convergence after removal of a particle diagonal -/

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

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

open DiagonalEnergy

theorem tube_information (hf : Core F) (hij : i ≠ j) (ha : 0 < a) :
    Tendsto (fun m => information a (factor i j m * F)) atTop (𝓝 (information a F)) := by
  obtain ⟨B,hB,hb⟩ := tube_majorant hf hij ha
  have ht : Tendsto (fun m => ∫ V in tsupport F, density a (factor i j m * F) V)
      atTop (𝓝 (∫ V in tsupport F, density a F V)) := by
    refine tendsto_integral_of_dominated_convergence B ?_ hB ?_ ?_
    · exact fun m => ((hf.tube i j m).integrable ha).aestronglyMeasurable.restrict
    · exact fun m => ae_of_all _ (hb m)
    filter_upwards [ae_restrict_of_ae (tube_density_eventually hf hij a)] with V hv
    exact tendsto_const_nhds.congr' (hv.mono fun _ hh => hh.symm)
  have hz (m) : (∫ V in tsupport F, density a (factor i j m * F) V) =
      information a (factor i j m * F) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun V hv =>
      zero_off_support (hf.tube i j m).regular (fun h => hv (tsupport_mul_subset_right h)) a
  have he : (∫ V in tsupport F, density a F V) = information a F :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hv => zero_off_support hf.regular hv a
  simpa only [hz,he] using ht

theorem state_approx {S : ℕ → Configuration n → ℝ} (hf : MemLp F 2 volume)
    (hg : ∀ m, MemLp (S m) 2 volume)
    (hd : ∀ m V, S m V ∈ Icc 0 (F V))
    (he : ∀ᵐ V ∂volume, ∀ᶠ m in atTop, S m V = F V) :
    Tendsto (fun m => (hg m).toLp _) atTop (𝓝 (hf.toLp F)) := by
  have h₀ : Tendsto (fun m => ∫ V, (S m V - F V)^2) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _ : Configuration n, (0:ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun V => (F V)^2)
      (fun m => ((hg m).sub hf).integrable_sq.aestronglyMeasurable)
      hf.integrable_sq (fun m => ae_of_all _ fun V => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _),sub_sq_comm]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hd m V).2)
        (sub_le_self _ (hd m V).1) 2
    filter_upwards [he] with V hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with m hm
    simp [hm]
  have h₁ (m : ℕ) : ‖(hg m).toLp _ - hf.toLp F‖^2 = ∫ V, (S m V - F V)^2 := by
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hg m).toLp _) (hf.toLp F),
      (hg m).coeFn_toLp,hf.coeFn_toLp] with V h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← h₁] at h₀
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h₀.sqrt

theorem tube_state (hf : Core F) (hij : i ≠ j) :
    Tendsto (fun m => (hf.tube i j m).state) atTop (𝓝 hf.state) := by
  refine state_approx hf.mem (fun m => (hf.tube i j m).mem)
    (fun m V => ⟨(hf.tube i j m).pos V,?_⟩) ?_
  · exact mul_le_of_le_one_left (hf.pos V) (factor_range i j m V).2
  filter_upwards [ae_velocities_ne hij] with V hV
  filter_upwards [factor_eventually_one hV] with m hm
  rw [Pi.mul_apply,hm,one_mul]

end ParticleFI
end FengWangKac.Boltzmann
