import FengWangKac.LandauLocalNorms

/-!
# A continuous scalar mass and a local supremum bound

Lean assigns zero to the integral of a nonintegrable slice. To use
continuity of the mass alone, we first rule out zeros. Up to a first
crossing of a small positive mass level all slices are integrable.
The diffusion upper estimate and the lower Gaussian barrier then
give a strictly larger mass at that crossing.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac

def LocalLandauCeiling (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ K

namespace LandauTopology

private theorem lower_until {m : ℝ → ℝ} {T b : ℝ} (_hT : 0 < T) (hb : 0 < b)
    (hc : ContinuousOn m (Ici 0)) (h₀ : m 0 = 1)
    (h : ∀ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, 0 < m t) → b ≤ m s) :
    ∀ s ∈ Icc 0 T, 0 < m s := by
  let ε := min 1 b / 2
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε < 1 := (half_lt_self (lt_min zero_lt_one hb)).trans_le (min_le_left _ _)
  have h₂ : ε < b := (half_lt_self (lt_min zero_lt_one hb)).trans_le (min_le_right _ _)
  intro s hs
  by_contra! hz
  let F := fun t : ℝ => m (max t 0)
  have hF : Continuous F := hc.comp_continuous (by fun_prop) fun t => le_max_right t (0:ℝ)
  have hv (t) (ht : 0 ≤ t) : F t = m t := by simp [F,max_eq_left ht]
  have hm : ε ∈ Icc (F s) (F 0) := by
    rw [hv s hs.1,hv 0 le_rfl,h₀]
    exact ⟨hz.trans hε.le,h₁.le⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hs.1 hF.continuousOn hm
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).inter_right
    (isClosed_singleton (x := ε) |>.preimage hF)
  obtain ⟨q,⟨hq,hq'⟩,hmin⟩ := hk.exists_isMinOn
    ⟨r,⟨hr.1,hr.2.trans hs.2⟩,he⟩ continuousOn_id
  change F q = ε at hq'
  have hp : ∀ t ∈ Icc 0 q, 0 < m t := by
    intro t ht
    by_contra! hz'
    have hm' : ε ∈ Icc (F t) (F 0) := by
      rw [hv t ht.1,hv 0 le_rfl,h₀]
      exact ⟨hz'.trans hε.le,h₁.le⟩
    obtain ⟨z,hh,hz''⟩ := intermediate_value_Icc' ht.1 hF.continuousOn hm'
    have he' : q ≤ z := hmin (show z ∈ _ from
      ⟨⟨hh.1,hh.2.trans (ht.2.trans hq.2)⟩,hz''⟩)
    have htq := le_antisymm ht.2 (he'.trans hh.2)
    rw [htq,← hv q hq.1,hq'] at hz'
    exact hε.not_ge hz'
  rw [hv q hq.1] at hq'
  exact h₂.not_ge ((h q hq hp).trans_eq hq')

end LandauTopology

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem IsClassicalLandauSolution.local_norms_of_continuous_mass
    (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hu : LocalLandauCeiling u)
    (hm : ContinuousOn (fun t => ∫ v, u t v) (Ici 0)) :
    LocallyBoundedLandau u := by
  intro T hT
  obtain ⟨A,ha⟩ := hu T hT
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hm.mono fun _ ht => ht.1)
  let K := max 1 (max A B)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hub (s) (hs : s ∈ Icc (0:ℝ) T) (v) : u s v ≤ K :=
    (ha s hs v).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmb (s) (hs : s ∈ Icc (0:ℝ) T) : (∫ v, u s v) ≤ K :=
    (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (hb s hs).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let C := 10*K + MomentCoefficient.upper K
  have hC : 0 < C := add_pos (by positivity) (MomentCoefficient.upper_pos hK.le)
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let b := 2 * a.L₁
  let κ := 2 * b * (3*C) + 1
  have hd : 0 < d := exp_pos _
  have hb' : 0 < b := mul_pos zero_lt_two a.gradient_pos
  have hκ : 0 < κ := by unfold κ; positivity
  let G := gaussianBarrier d b κ T
  have hg : Integrable G := by
    have he : G = fun v => d * (exp (-b*‖v‖^2) * exp (-(κ*T))) := by
      funext v
      simp only [G,gaussianBarrier,sub_eq_add_neg,exp_add]
    rw [he]
    exact ((gaussian_integrable_velocity hb').mul_const _).const_mul _
  have hg' : 0 < ∫ v, G v :=
    integral_pos_of_integrable_nonneg_nonzero (by unfold G gaussianBarrier; fun_prop) hg
      (fun v => (gaussianBarrier_pos hd _ _ _ _).le) (gaussianBarrier_pos hd b κ T 0).ne'
  have hp : ∀ s ∈ Icc (0:ℝ) T, 0 < ∫ v, u s v := by
    refine LandauTopology.lower_until hT hg' hm hi.mass ?_
    intro s hs hp
    have hi' (t) (ht : t ∈ Icc 0 s) : Integrable (u t) :=
      Integrable.of_integral_ne_zero (hp t ht).ne'
    have hq (t) (ht : 0 < t) (hts : t ≤ s) (v p : Velocity) :
        landauQuadratic (u t) v p ≤ C * ‖p‖^2 :=
      MomentCoefficient.bounded_mass_upper hK.le (hi' t ⟨ht.le,hts⟩) (h.nonneg t ht.le)
        (hmb t ⟨ht.le,hts.trans hs.2⟩) (hub t ⟨ht.le,hts.trans hs.2⟩) v p
    refine integral_mono hg (hi' s ⟨hs.1,le_rfl⟩) fun v => ?_
    refine le_trans ?_ (h.finite_lower_until hi hC hq s hs.1 le_rfl v)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hs.2 hκ.le) _)) hd.le
  exact ⟨K,fun s hs hs' => ⟨Integrable.of_integral_ne_zero (hp s ⟨hs.le,hs'⟩).ne',
    hmb _ ⟨hs.le,hs'⟩,hub _ ⟨hs.le,hs'⟩⟩⟩

theorem local_norms_of_unit_mass (hu : LocalLandauCeiling u)
    (hm : ∀ t, 0 ≤ t → (∫ v, u t v) = 1) : LocallyBoundedLandau u := by
  intro T hT
  obtain ⟨K,hK⟩ := hu T hT
  refine ⟨max 1 K,?_⟩
  intro t ht ht'
  exact ⟨Integrable.of_integral_ne_zero ((hm t ht.le).trans_ne one_ne_zero),
    (hm t ht.le).le.trans (le_max_left _ _),fun v => (hK t ⟨ht.le,ht'⟩ v).trans (le_max_right _ _)⟩

end FengWangKac
