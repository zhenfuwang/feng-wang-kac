import FengWangKac.OrderedTraceBasic
import FengWangKac.HigherTraceMaximum

/-!
# Propagation from positive times

For a fixed observation point, choose a starting time at which the
one-sided bound holds on the entire support of the localized upper
tensor. The differential estimates and the lower tensor bound determine
a constant independent of this choice.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher Bernstein

section
variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {m : ℕ}
  {C c I D B : ℝ} {χ : Velocity → ℝ}

theorem coupled_of_trace (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (htrace : UpperTrace (m+1) u I)
    (hbound : ∀ t, 0 ≤ t → ∀ v, scaled m u t v ≤ B)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hb : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weight (m+1) χ u) t v ≤
        C * (scaled (m+1) u t v + 1) / bracket v)
    (hlow : ∀ t, 0 < t → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weight m 1 u) t v ≤
        (-c * scaled (m+1) u t v + D) / bracket v)
    (T : ℝ) (hT : 0 < T) (v : Velocity) (hv : χ v = 1) :
    scaled (m+1) u T v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B := by
  let Z := weight (m+1) χ u
  let V := weight m 1 u
  let W := scaled (m+1) u
  have h₂ := weightedCutoff_smooth (m+1) hχ
  have h₁ := weightedCutoff_smooth m (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul (ratio_continuous_positive _ hu hp)
  have hw : ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul (ratio_continuous_positive _ hu hp)
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weight (m+1) χ u from rfl,weight_eq]
    exact mul_le_of_le_one_left (scaled_nonneg _ _ _ _) (hb x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weight_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hzero (t : ℝ) (x : Velocity) (hx : R < ‖x‖) : Z t x = 0 := by
    have hh : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z,weight_eq,hh,zero_mul]
  obtain ⟨δ,hδ,hi⟩ := htrace R
  have ha : 0 < min δ T := lt_min hδ hT
  have hstart (x : Velocity) : Z (min δ T) x ≤ I := by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (hle _ _).trans (hi _ ha (min_le_left _ _) x hx)
    · rw [hzero _ _ hx]
      exact hI
  refine localized_estimate_from_positive (Z := Z) (V := V) (W := W) σ
    (fun t => logGradient (u t)) hC hc hI hz hw ?_ ?_ ⟨R,fun t _ => hzero t⟩
    ⟨_,⟨ha,min_le_right _ _⟩,hstart⟩ ?_
    (fun t _ => hle t) ?_ (fun t ht => hlow t ht.1) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth (m+1) hf (hp t ht))).of_le hh,
      (h₁.mul (ratio_smooth m hf (hp t ht))).of_le hh⟩
  · intro t ht x
    exact ⟨(ratio_time (m+1) h hu ht (hp t ht) x).const_mul _,
      (ratio_time m h hu ht (hp t ht) x).const_mul _⟩
  · intro t ht x
    simp only [V,weight_eq,Pi.one_apply,one_mul]
    exact ⟨scaled_nonneg _ _ _ _,hbound t ht.1.le x⟩
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hb x).1 fun heq => by
      simp only [Z,weight_eq,← heq,zero_mul,lt_self_iff_false] at hpos
    exact htop t ht.1 x hχx

end

variable {l L G I B P Q : ℝ} {m : ℕ}

theorem propagate_of_trace (hm : 0 < m) (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G)
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ K > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      UpperTrace (m+1) u I →
      (∀ t, 0 ≤ t → ∀ v, scaled m u t v ≤ B) →
      (∀ v, scaled (m+1) u 0 v ≤ I) →
      Differential m P u σ → Differential (m+1) Q u σ →
      ∀ t, 0 ≤ t → ∀ v, scaled (m+1) u t v ≤ K := by
  obtain ⟨A,hA,c,hc,hq⟩ := landau_anisotropic_of_gaussian hL hl
  obtain ⟨D,hD,hw,hcut⟩ := exists_weightedCutoff hA hG
  let C := Q + 9 * D (m+1)
  let E := (P + 9 * D m) * (B + 1) + c / 2 * G ^ 2 * B
  let b := c / 4
  have hC : 0 < C := add_pos hQ (mul_pos (by norm_num) (hD _))
  have hb : 0 < b := by unfold b; positivity
  have hE : 0 < E := by have := hD m; unfold E; positivity
  let K := max I (C + (C+1)/b * E) + (C+1)/b * B
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : 0 < C + (C+1)/b * E) (le_max_right _ _)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro u σ h hu hg hgrad htr hbound hi hlo hhi T hT v
  rcases hT.eq_or_lt with rfl | hT
  · exact (hi v).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hp (t) (ht : 0 < t) := (hg t ht.le).pos
  have ha (t) (ht : 0 < t) (x : Velocity) :=
    ((hq _ (fun w => (hp t ht w).le) (hg t ht.le).mass (hg t ht.le).upper).frame_bounds
      x (σ t x) (h.factor t ht x)).1
  refine coupled_of_trace (D := E) h hu hp htr hbound hC.le hb hI hχ hk hχb ?_ ?_ T hT v hv
  · intro t ht x hx
    have he : 0 ≤ energy (m+1) (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos (m+1) hx).le he) zero_le_two
    exact (hhi.localized (Nat.succ_pos _) h hu ht (hp t ht) (hgrad t ht.le x)
      hχ hx (hχb x).2 hQ.le (hD _).le (hχe (m+1)) (fun w => (ha t ht x w).2)).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht x
    have hd := hlo.localized hm h hu ht (hp t ht) (hgrad t ht.le x)
      (show ContDiff ℝ ∞ (1 : Velocity → ℝ) from contDiff_const)
      zero_lt_one le_rfl hP.le (hD _).le (hw m) (fun w => (ha t ht x w).2)
    have he := energy_lower m (smooth_space hu ht) (hp t ht) hc (fun p => (ha t ht x p).1)
    have hx : bernsteinX (u t) x ≤ G ^ 2 * bracket x ^ 2 := by
      simpa only [bernsteinX,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgrad t ht.le x) 2
    exact hd.trans (absorption m (bracket_pos x) hc hP.le (hD m).le
      (ratio_nonneg _ _ _) (hbound t ht.le x) hx he)

end FengWangKac.Ordered
