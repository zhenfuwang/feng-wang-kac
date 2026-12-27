import FengWangKac.BoltzmannSupportedGain
import FengWangKac.BoltzmannEntropyBalance
import FengWangKac.BoltzmannData

/-! # Local reference estimates from the cutoff Boltzmann equation -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}

theorem measurable_Q (W : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry fun t => Q W (u t) (u t)) := by
  let g := fun (z : ((ℝ × Velocity) × Velocity) × Direction) =>
    (((z.1.1.2,z.1.2) : Pair),z.2)
  have hg : Measurable g := by unfold g; fun_prop
  have ht : Measurable (fun z : ((ℝ × Velocity) × Velocity) × Direction => z.1.1.1) := by
    fun_prop
  have ho := continuous_outgoing.measurable.comp hg
  have hm := (W.measurable.comp hg).mul
    (((hu.comp (ht.prodMk ho.fst)).mul (hu.comp (ht.prodMk ho.snd))).sub
      ((hu.comp (ht.prodMk hg.fst.fst)).mul (hu.comp (ht.prodMk hg.fst.snd))))
  change Measurable (fun z : ℝ × Velocity => Q W (u z.1) (u z.1) z.2)
  simp_rw [Q_eq]
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν := surface)).integral_prod_right'
    (ν := volume)).measurable

structure GaussianCurve (u : ℝ → Velocity → ℝ) (T c C a A : ℝ) : Prop where
  time : 0 ≤ T
  measurable : Measurable (Function.uncurry u)
  density : ∀ t ∈ Icc 0 T, PositiveDensity (u t)
  bounds : ∀ t ∈ Icc 0 T, TwoGaussians (u t) c C a A

def SolvesCutoff (W : Rate) (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop :=
  ∀ᵐ v ∂volume, ∀ t ∈ Icc 0 T, u t v = u 0 v + ∫ r in (0:ℝ)..t, Q W (u r) (u r) v

namespace GaussianCurve

theorem datum (h : GaussianCurve u T c C a A) (ht : t ∈ Icc 0 T) :
    GaussianDatum (u t) C a := by
  have hg := h.bounds t ht
  have hf := h.density t ht
  exact ⟨hg.upper_pos,hg.decay,hf.integrable,hf.mass,
    ae_of_all _ fun v => ⟨(hg.pos v).le,hg.upper v⟩⟩

theorem initial (h : GaussianCurve u T c C a A) : GaussianDatum (u 0) C a :=
  h.datum (left_mem_Icc.mpr h.time)

theorem reference (h : GaussianCurve u T c C a A) (hw : W.pair.Bounded L)
    (hs : SolvesCutoff W u T) (R : ℝ) :
    TimeReference u (fun t => Q W (u t) (u t)) 0 T R (gaussianFloor c A R)
      (max C (collisionBound C a L)) := by
  have h₀ := h.bounds 0 (left_mem_Icc.mpr h.time)
  refine ⟨h.time,h₀.floor_pos R,?_,h.density,h.measurable,measurable_Q W h.measurable,
    fun t ht v hv => ⟨(h.bounds t ht).local_floor hv,
      ((h.bounds t ht).upper_const v).trans (le_max_left _ _)⟩,
    fun t ht v _ => ((h.bounds t ht).collision (h.density t ht) hw v).trans
      (le_max_right _ _),hs.mono fun _ hv _ => hv⟩
  refine le_trans ?_ (le_max_left _ _)
  have hc : c ≤ C := by simpa [bell] using (h₀.lower 0).trans (h₀.upper 0)
  exact le_trans (mul_le_of_le_one_right h₀.lower_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h₀.exponent.le) (sq_nonneg _)))) hc

end GaussianCurve
end FengWangKac.Boltzmann
