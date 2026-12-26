import FengWangKac.OrderedLocalized
import FengWangKac.HigherMaximum

/-!
# Maximum principle for a pair of consecutive orders

The upper tensor is localized at an arbitrary observation point. The
lower tensor is controlled by the induction hypothesis on all velocities.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {m : ℕ}
  {C c I D B : ℝ} {χ : Velocity → ℝ}

/-- Joint continuity of the normalized square, including the initial slice. -/
def Trace (m : ℕ) (u : ℝ → Velocity → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × Velocity => ratio m (u z.1) z.2) (Ici 0 ×ˢ univ)

theorem scaled_nonneg (m : ℕ) (u : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) :
    0 ≤ scaled m u t x :=
  div_nonneg (ratio_nonneg _ _ _) (pow_nonneg (bracket_pos _).le _)

theorem coupled (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hl : Trace m u) (hr : Trace (m+1) u)
    (hbound : ∀ t, 0 ≤ t → ∀ v, scaled m u t v ≤ B)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hinit : ∀ v, scaled (m+1) u 0 v ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hb : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weight (m+1) χ u) t v ≤
        C * (scaled (m+1) u t v + 1) / bracket v)
    (hlow : ∀ t, 0 < t → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weight m 1 u) t v ≤
        (-c * scaled (m+1) u t v + D) / bracket v)
    (T : ℝ) (hT : 0 ≤ T) (v : Velocity) (hv : χ v = 1) :
    scaled (m+1) u T v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B := by
  let Z := weight (m+1) χ u
  let V := weight m 1 u
  let W := scaled (m+1) u
  have h₂ := weightedCutoff_smooth (m+1) hχ
  have h₁ := weightedCutoff_smooth m (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul hr
  have hw : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul hl
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weight (m+1) χ u from rfl,weight_eq]
    exact mul_le_of_le_one_left (scaled_nonneg _ _ _ _) (hb x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weight_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  refine localized_estimate (Z := Z) (V := V) (W := W) σ (fun t => logGradient (u t))
    hT hC hc hI hz hw ?_ ?_ ⟨R,?_⟩ (fun x => (hle 0 x).trans (hinit x))
    ?_ (fun t _ => hle t) ?_ (fun t ht => hlow t ht.1) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth (m+1) hf (hp t ht))).of_le hh,
      (h₁.mul (ratio_smooth m hf (hp t ht))).of_le hh⟩
  · intro t ht x
    exact ⟨(ratio_time (m+1) h hu ht (hp t ht) x).const_mul _,
      (ratio_time m h hu ht (hp t ht) x).const_mul _⟩
  · intro t _ x hx
    have hzero : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z,weight_eq,hzero,zero_mul]
  · intro t ht x
    simp only [V,weight_eq,Pi.one_apply,one_mul]
    exact ⟨scaled_nonneg _ _ _ _,hbound t ht.1 x⟩
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hb x).1 fun heq => by
      simp only [Z,weight_eq,← heq,zero_mul,lt_self_iff_false] at hpos
    exact htop t ht.1 x hχx

end FengWangKac.Ordered
