import FengWangKac.FiniteTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # An integral Grönwall inequality with time-dependent rate -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : ℕ → E} {C x r t L : ℝ}

open MeasureTheory
variable {T δ : ℝ} {y g k Q : ℝ → ℝ}

theorem variable_gronwall (hT : 0 ≤ T) (hk : Continuous k) (hp : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hQ : ∀ s, HasDerivAt Q (k s) s) (hg : IntervalIntegrable g volume 0 T)
    (he : ∀ s ∈ Icc 0 T, y s ≤ δ + ∫ r in (0:ℝ)..s, g r)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T), g s ≤ k s*y s) :
    y T ≤ δ*exp (Q T - Q 0) := by
  let p (s : ℝ) := min T (max 0 s)
  have hpm (s) : p s ∈ Icc 0 T := ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩
  let u (s) := δ + ∫ r in (0:ℝ)..p s, g r
  have hu : Continuous u := by
    have h := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact continuous_const.add (h.comp_continuous (by unfold p; fun_prop) hpm)
  have he' (s) (hs : s ∈ Icc 0 T) : u s = δ + ∫ r in (0:ℝ)..s, g r := by
    simp only [u,p,max_eq_right hs.1,min_eq_right hs.2]
  have hy (s) (hs : s ∈ Icc 0 T) : y s ≤ u s := (he s hs).trans_eq (he' s hs).symm
  let v (s) := δ + ∫ r in (0:ℝ)..s, k r*u r
  have hc : Continuous (fun s => k s*u s) := hk.mul hu
  have hv (s) (hs : s ∈ Icc 0 T) : u s ≤ v s := by
    have hg' : IntervalIntegrable g volume 0 s := by
      apply hg.mono_set
      rw [uIcc_of_le hs.1,uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hs.2
    rw [he' s hs]
    unfold v
    rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
    refine add_le_add le_rfl (setIntegral_mono_ae_restrict hg'.1
      (hc.intervalIntegrable 0 s).1 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hs.2) hd] with r hr hr'
    have h : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans hs.2⟩
    exact hr'.trans (mul_le_mul_of_nonneg_left (hy r h) (hp r h))
  let f := fun s => v s*exp (-Q s)
  have hf (s) : HasDerivAt f (k s*u s*exp (-Q s)+v s*(exp (-Q s)*(-k s))) s :=
    ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add δ).mul (hQ s).neg.exp
  have hm : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have h := interior_subset hs
    rw [(hf s).deriv]
    linarith only [mul_le_mul_of_nonneg_right (hv s h) (mul_nonneg (hp s h) (exp_pos (-Q s)).le)]
  refine (hy T (right_mem_Icc.mpr hT)).trans ((hv T (right_mem_Icc.mpr hT)).trans ?_)
  have hh := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [f,show v 0 = δ by simp [v]] at hh
  rw [← le_div_iff₀ (exp_pos _) ] at hh
  rw [div_eq_mul_inv,← exp_neg,neg_neg,mul_assoc,← exp_add,add_comm,← sub_eq_add_neg] at hh
  exact hh

theorem decaying_gronwall {K B c : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hg : IntervalIntegrable g volume 0 T)
    (he : ∀ s ∈ Icc 0 T, y s ≤ δ + ∫ r in (0:ℝ)..s, g r)
    (hd : ∀ s ∈ Icc 0 T, g s ≤ K*B*exp (-c*B*s)*y s) :
    y T ≤ δ*exp (K/c) := by
  let Q := fun s => -(K/c)*exp (-c*B*s)
  have hQ (s : ℝ) : HasDerivAt Q (K*B*exp (-c*B*s)) s := by
    convert (((hasDerivAt_id' s).const_mul (-c*B)).exp.const_mul (-(K/c))) using 1
    field_simp
  refine (variable_gronwall hT (k := fun s => K*B*exp (-c*B*s)) (by fun_prop)
    (fun _ _ => by positivity) hQ hg he ?_).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) hδ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hd s ⟨hs.1.le,hs.2⟩
  simp only [Q,mul_zero,exp_zero,mul_one,sub_neg_eq_add]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg hK hc.le)) (exp_pos _).le)

end FengWangKac.Boltzmann
