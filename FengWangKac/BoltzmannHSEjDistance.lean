import FengWangKac.BoltzmannAppendixComparison

/-! # Distance formula for trajectories with distinct kinetic exponents -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ γ' ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def forcedRate (b : Angular) (γ γ' : ℝ) (u q : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  signum (u t v - q t v) * (rhs b γ u t v - rhs b γ' q t v)

theorem forced_measurable (b : Angular) (γ γ' : ℝ) (hu : Measurable (Function.uncurry u))
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (forcedRate b γ γ' u q)) :=
  (signum_measurable.comp (hu.sub hq)).mul ((rhs_measurable b γ hu).sub (rhs_measurable b γ' hq))

theorem forced_integrable (hu : Path b γ u T L) (hq : Path b γ' q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (hγ' : VerySoft γ') (t : ℝ) :
    Integrable (Function.uncurry (forcedRate b γ γ' (freeze u T) (freeze q T)))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have ho : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi := (tail_int (show 4 ≤ 4 by decide)).const_mul (L*L*price 4 b γ)
  have hj := (tail_int (show 4 ≤ 4 by decide)).const_mul (M*M*price 4 b γ')
  refine (ho.mul_prod (hi.add hj)).mono'
    (forced_measurable b γ γ' hu.measurable hq.measurable).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [Function.uncurry,forcedRate,norm_mul,one_mul,Pi.add_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) (signum_bound _)).trans
    ((norm_sub_le _ _).trans (add_le_add (hu.bound hb hγ _ _) (hq.bound hb hγ' _ _)))

theorem pointwise_forced (hu : Path b γ u T L) (hq : Path b γ' q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (hγ' : VerySoft γ') (ht : t ∈ Icc 0 T) (v : Velocity) :
    (∫ r in (0:ℝ)..t, forcedRate b γ γ' (freeze u T) (freeze q T) r v) =
      |u t v - q t v| - |u 0 v - q 0 v| := by
  have hc := ((hu.continuous v).sub (hq.continuous v)).mono (Icc_subset_Icc_right ht.2)
  refine Eq.trans ?_ (absolute_chain ht.1 hc ?_
    ((hu.interval hb hγ v t).sub (hq.interval hb hγ' v t)))
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    simp only [forcedRate,rhs,freeze_eq u (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩),
      freeze_eq q (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)]
  intro r hr
  have hr' : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
  simp only [rhs,freeze_eq u (Ioo_subset_Icc_self hr'),freeze_eq q (Ioo_subset_Icc_self hr')]
  exact (hu.equation v r hr').sub (hq.equation v r hr')

def forcedIntegral (b : Angular) (γ γ' : ℝ) (u q : ℝ → Velocity → ℝ) (T t : ℝ) :=
  ∫ v, forcedRate b γ γ' (freeze u T) (freeze q T) t v

theorem forced_distance (hu : Path b γ u T L) (hq : Path b γ' q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (hγ' : VerySoft γ') (ht : t ∈ Icc 0 T) :
    velocityL1 (u t) (q t) =
      velocityL1 (u 0) (q 0) + ∫ r in (0:ℝ)..t, forcedIntegral b γ γ' u q T r := by
  have h₀ := left_mem_Icc.mpr hu.time
  have hi := ((hu.integrable ht).sub' (hq.integrable ht)).abs
  have hj := ((hu.integrable h₀).sub' (hq.integrable h₀)).abs
  rw [← sub_eq_iff_eq_add',velocityL1,velocityL1,← integral_sub hi hj]
  unfold forcedIntegral
  rw [intervalIntegral.integral_of_le ht.1,
    integral_integral_swap (forced_integrable hu hq hb hγ hγ' t)]
  exact integral_congr_ae (ae_of_all _ fun v =>
    (pointwise_forced hu hq hb hγ hγ' ht v).symm.trans (intervalIntegral.integral_of_le ht.1))

end Appendix

end FengWangKac.Boltzmann
