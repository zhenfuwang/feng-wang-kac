import FengWangKac.SharpControlledPowers
import FengWangKac.SharpSobolevFlow
import FengWangKac.SharpTailOriginal

/-! # Power estimates and smoothed particle solutions for the Sobolev flow -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

theorem PowerData.smooth_solution {l U G H h : ℝ} (d : PowerData l U G H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < n) :
    ∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧
      P 0 = tensorDensity (smooth h (u 0)) ∧ UniqueWeakKacFrom P := by
  have g := d.averaged_profile hh hh' 0 le_rfl
  have hs := d.smoothed hh hh' 1 one_pos
  have h₀ := radialInput_density hs.lower hs.upper g
    (smooth_contDiff d.initial.continuous hh).continuous n
  obtain ⟨P,hP,hb,he⟩ := h₀.realize one_pos (tensorDensity_mass_one g.mass)
  refine ⟨P,hP,by simpa using he.symm,?_⟩
  intro F hF hf t ht
  exact (@unique_of_reciprocal_contraction n F P (fun _ hw => hw.reciprocal_contraction hn)
    hF hP hb hf.symm t ht).symm

theorem powers_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0:ℝ), ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
      AllPowers u T p M ∧ ∀ {n : ℕ}, 0 < n → ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧
          P 0 = tensorDensity (smooth h (u 0)) ∧ UniqueWeakKacFrom P := by
  let a := SobolevData.bounds hL hJ hK
  obtain ⟨p,hp,M,hM,h⟩ := powers_of_control a hT
  obtain ⟨_,_,_,_,_,_,_,_,hr⟩ := power_data_of_control a
  refine ⟨p,hp,M,hM,?_⟩
  intro u hi hu
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ha := hi.control hc hL hJ hK
  have hd := hr u ha hv.trajectory hv.smooth hv.norms
  exact ⟨h u ha hv.trajectory hv.smooth hv.norms, fun hn _ hh hh' => hd.smooth_solution hh hh' hn⟩

end FengWangKac.Sharp
