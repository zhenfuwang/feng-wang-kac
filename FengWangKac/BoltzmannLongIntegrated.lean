import FengWangKac.BoltzmannLongCutWeak

/-! # Space-time integration for quadratic observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem tested_flux (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T)
    (hm : Measurable (Function.uncurry q)) (hk : ∀ r ∈ Icc 0 T, QuadraticTest (q r) K) :
    Integrable (fun z : ℝ × Velocity => q z.1 z.2 * softQ b γ (freeze u T z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hi := energy_bell (half_pos (half_pos h.initial.bounds.decay)) (fluxConstant L C a b)
  refine ((hi.const_mul K).comp_snd (volume.restrict (Ioc 0 t))).mono'
    (hm.mul (measurable_softQ b γ h.curve.measurable)).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 t)).prod volume, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)
  filter_upwards [hh] with z hz
  rw [freeze_eq u hz]
  exact (hk z.1 hz).majorant (soft_majorant (h.slice _ hz) hb hγ _)

theorem QuadraticTest.equation (h : QuadraticTest ψ K) (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (fun r => ∫ v, ψ v * softQ b γ (u r) v) volume 0 t ∧
    (∫ v, ψ v * u t v) - (∫ v, ψ v * u 0 v) =
      ∫ r in (0:ℝ)..t, ∫ v, ψ v * softQ b γ (u r) v := by
  let F := fun r v => ψ v * softQ b γ (freeze u T r) v
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) :=
    tested_flux (q := fun _ => ψ) hu hb hγ ht (h.measurable.comp measurable_snd) (fun _ _ => h)
  have he : (fun r => ∫ v, ψ v * softQ b γ (u r) v) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun r => ∫ v, F r v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold F
    rw [freeze_eq u (show r ∈ Icc (0:ℝ) T from ⟨hr.1.le,hr.2.trans ht.2⟩)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi.integral_prod_left.congr he.symm),?_⟩
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae he,
    integral_integral_swap (f := F) hi,← integral_sub (h.integrable (hu.slice t ht))
      (h.integrable hu.initial)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hh := hu.frozen_equation v ht
  rw [freeze_eq u ht,freeze_eq u (left_mem_Icc.mpr hu.time)] at hh
  dsimp only [F]
  rw [integral_const_mul,← mul_sub,hh,add_sub_cancel_left,intervalIntegral.integral_of_le ht.1]

theorem QuadraticTest.conserved (h : QuadraticTest ψ K) (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T)
    (hi : ∀ x, collisionChange ψ x = 0) :
    (∫ v, ψ v * u t v) = ∫ v, ψ v * u 0 v := by
  apply sub_eq_zero.mp
  rw [(h.equation hu hb hγ ht).2,intervalIntegral.integral_of_le ht.1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  exact h.invariant (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩) hb hγ hi

end LongTime

end FengWangKac.Boltzmann
