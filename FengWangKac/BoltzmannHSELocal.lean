import FengWangKac.BoltzmannHSEPositive

/-! # Local conservative solution of the hard-sphere equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}

open LongTime

theorem mass_source (hf : TwoGaussians f c C a A) (hm : Measurable f) :
    (∫ v, Q sphereRate f f v) = 0 := by
  have ht : QuadraticTest (fun _ => 1) 1 := by
    refine ⟨measurable_const,zero_le_one,fun v => ?_⟩
    rw [norm_one,one_mul]
    exact linearEnergy_one _
  simpa only [one_mul] using weak_invariant hf hm ht (fun e => by simp [collisionChange])

theorem Cone.time_int (hu : Cone u T C a) (ht : t ∈ Icc 0 T) :
    Integrable (fun z : ℝ × Velocity => Q sphereRate (u z.1) (u z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hi := (energy_bell (half_pos hu.decay) (C*exp 1)).const_mul (2*pressure C a)
  refine (hi.comp_snd (volume.restrict (Ioc 0 t))).mono'
    (measurable_Q sphereRate hu.measurable).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 t)).prod volume, z.1 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh] with z hz
  rw [Real.norm_eq_abs]
  have hs : z.1 ∈ Icc 0 T := ⟨hz.1.le,hz.2.trans ht.2⟩
  refine ((hu.enlarged hs).collision z.2).trans_eq ?_
  change _ = 2 * pressure C a * (linearEnergy z.2 * bell (C * exp 1) (a/2) z.2)
  rw [← mul_assoc]
  rfl

theorem Cone.mass (hu : Cone u T C a) (hT : 0 ≤ T)
    (hf : TwoGaussians f c C a A) (hp : PositiveDensity f)
    (he : ∀ r ∈ Icc 0 T, ∀ v, u r v = next f T u r v) (ht : t ∈ Icc 0 T) :
    (∫ v, u t v) = 1 := by
  have hi := hu.time_int ht
  have hx (v : Velocity) : u t v = f v + ∫ r in Ioc 0 t, Q sphereRate (u r) (u r) v := by
    rw [(hu.equation hT hf he ht v).1,intervalIntegral.integral_of_le ht.1]
  rw [funext hx,integral_add hp.integrable hi.integral_prod_right,hp.mass,
    ← integral_integral_swap (f := fun r v => Q sphereRate (u r) (u r) v) hi]
  refine (congrArg ((1:ℝ) + ·) (setIntegral_eq_zero_of_forall_eq_zero ?_)).trans (add_zero _)
  intro r hr
  exact mass_source (hu.bounds hT hf he ⟨hr.1.le,hr.2.trans ht.2⟩) (hu.slice _)

def kineticEnergy (f : Velocity → ℝ) := ∫ v, f v * ‖v‖^2

theorem kinetic_of_density (hp : PositiveDensity f) (hf : TwoGaussians f c C a A) :
    KineticBound f (kineticEnergy f) := by
  refine ⟨fun v => (hp.pos v).le,hp.mass,?_,le_rfl⟩
  simpa only [mul_comm] using energy_int hp hf

theorem kinetic_of_moments (hp : PositiveDensity g) (hg : TwoGaussians g c C a A)
    (hk : KineticBound f E) (hm : SameMoments g f) : KineticBound g E := by
  refine ⟨fun v => (hp.pos v).le,hp.mass,(kinetic_of_density hp hg).integrable,?_⟩
  have he : (∫ v, g v * ‖v‖^2) = ∫ v, f v * ‖v‖^2 := by
    simpa only [mul_comm] using hm.energy
  exact he.trans_le hk.energy

/-- Local existence with lifetime determined by the upper bound alone.
All three collision invariants are preserved by `Strip.conserved`. -/
theorem solve (hf : TwoGaussians f c C a A) (hm : Measurable f) (hk : KineticBound f E)
    (hT : 0 ≤ T) (ht : T ≤ lifetime C a) :
    ∃ u, u 0 = f ∧ Strip u T (C * exp 1) (a/2) E := by
  obtain ⟨u,hu,he⟩ := fixed_point ⟨hm,hk.nonneg,hf.upper,hf.decay⟩ hf.upper_pos.le ht
  have hp : PositiveDensity f := ⟨hf.pos,hk.mass⟩
  have hb {t : ℝ} (h : t ∈ Icc 0 T) := hu.bounds hT hf he h
  have hq {t : ℝ} (h : t ∈ Icc 0 T) := hu.equation hT hf he h
  have hi : u 0 = f := by
    ext v
    simpa using (hq (left_mem_Icc.mpr hT) v).1
  have hd (r) (hr : r ∈ Icc 0 T) : PositiveDensity (u r) :=
    ⟨(hb hr).pos,hu.mass hT hf hp he hr⟩
  have eq (t) (h : t ∈ Icc 0 T) (v) : u t v = u 0 v +
      ∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v := by
    rw [hi]
    exact (hq h v).1
  have hz := hb (left_mem_Icc.mpr hT)
  refine ⟨u,hi,hT,hz.upper_pos,hz.decay,hu.measurable,?_,fun _ hr => (hb hr).upper,
    ⟨_,hz.lower_pos,_,hz.exponent,fun _ hr => (hb hr).lower⟩,eq⟩
  intro t h
  have hi' : KineticBound (u 0) E := hi.symm ▸ hk
  apply kinetic_of_moments (hd _ h) (hb h) hi'
  have hh := Icc_subset_Icc (show (0:ℝ) ≤ 0 from le_rfl) h.2
  exact moments_eq ⟨h.1,hu.measurable,fun _ hr => hd _ (hh hr),fun _ hr => hb (hh hr)⟩
    (ae_of_all _ fun v _ hr => eq _ (hh hr) v)

end FengWangKac.Boltzmann.HSE
