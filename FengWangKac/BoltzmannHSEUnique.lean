import FengWangKac.BoltzmannHSEJoin

/-! # Uniqueness for pointwise Gaussian solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


namespace Strip

theorem asCone (hu : Strip u T C a E) (hT : T ≤ lifetime C a) : Cone u T C a :=
  ⟨hu.upper_pos.le,hu.decay,hT,hu.measurable,
    fun _ ht => (hu.kinetic _ ht).nonneg,
    fun _ ht v => (hu.upper _ ht v).trans (roof_base hu.upper_pos.le ht.1 _)⟩

theorem local_unique (hu : Strip u T C a E) (hu' : Strip u' T C a E)
    (hi : u 0 = u' 0) (hT : T ≤ lifetime C a) (ht : t ∈ Icc 0 T) : u t = u' t := by
  have h := hu.asCone hT
  have h' := hu'.asCone hT
  have hh (n : ℕ) : ∀ r ∈ Icc 0 T, ∀ v, |u r v - u' r v| ≤ (1/2:ℝ)^n * roof C a r v := by
    induction n with
    | zero =>
      intro r hr v
      rw [pow_zero,one_mul]
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ (h'.nonneg r hr v)).trans (h.upper r hr v),
         (sub_le_self _ (h.nonneg r hr v)).trans (h'.upper r hr v)⟩
    | succ n ih =>
      intro r hr v
      rw [hu.equation r hr v,hu'.equation r hr v,hi,add_sub_add_left_eq_sub,pow_succ,
        mul_one_div]
      exact h.contraction h' (by positivity) ih hr v
  ext v
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one
  have hlim := hp.mul_const (roof C a t v)
  rw [zero_mul] at hlim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim fun n => hh n _ ht v))

theorem unique_same (hu : Strip u T C a E) (hu' : Strip u' T C a E)
    (hi : u 0 = u' 0) (ht : t ∈ Icc 0 T) : u t = u' t := by
  let d := lifetime C a
  have hd : 0 < d := lifetime_pos hu.upper_pos.le hu.decay
  have hh (n : ℕ) : ∀ r ∈ Icc 0 T, r ≤ n*d → u r = u' r := by
    induction n with
    | zero =>
      intro r hr hh
      rw [Nat.cast_zero,zero_mul] at hh
      rwa [le_antisymm hh hr.1]
    | succ n ih =>
      intro r hr hh
      rcases le_total r (n*d) with hs|hs
      · exact ih r hr hs
      have hn : 0 ≤ n*d := by positivity
      have hl : 0 ≤ r-n*d := sub_nonneg.mpr hs
      have hm : (r-n*d)+n*d ≤ T := by simpa using hr.2
      have he := ih _ ⟨hn,hs.trans hr.2⟩ le_rfl
      have hδ : r-n*d ≤ lifetime C a := by
        rw [Nat.cast_succ,add_mul,one_mul] at hh
        change _ ≤ d
        linarith
      have hu₁ := hu.window hn hl hm
      have hu₂ := hu'.window hn hl hm
      simpa using (hu₁.local_unique hu₂ (by simpa using he) hδ (right_mem_Icc.mpr hl))
  obtain ⟨n,hn⟩ := exists_nat_gt (t / d)
  exact hh n _ ht ((div_lt_iff₀ hd).mp hn).le

theorem unique (hu : Strip u T C a E) (hu' : Strip u' S C' a' E)
    (hi : u 0 = u' 0) (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 S) : u t = u' t := by
  have hC : 0 < max C C' := hu.upper_pos.trans_le (le_max_left _ _)
  have ha := lt_min hu.decay hu'.decay
  have h := (hu.restrict ht).rebind hC ha (fun _ hr v =>
    ((hu.restrict ht).upper _ hr v).trans (bell_order hC.le (le_max_left _ _) (min_le_left _ _) v))
  have h' := (hu'.restrict ht').rebind hC ha (fun _ hr v =>
    ((hu'.restrict ht').upper _ hr v).trans
      (bell_order hC.le (le_max_right _ _) (min_le_right _ _) v))
  exact h.unique_same h' hi (right_mem_Icc.mpr ht.1)

theorem congr (hu : Strip u T C a E) (hm : Measurable (Function.uncurry u'))
    (he : EqOn u' u (Icc 0 T)) : Strip u' T C a E := by
  obtain ⟨c,hc,A,hA,hl⟩ := hu.lower
  refine ⟨hu.time,hu.upper_pos,hu.decay,hm,
    fun _ ht => (he ht).symm ▸ hu.kinetic _ ht,
    fun _ ht => (he ht).symm ▸ hu.upper _ ht,
    ⟨c,hc,A,hA,fun _ ht => (he ht).symm ▸ hl _ ht⟩,?_⟩
  intro t ht v
  rw [he ht,he (left_mem_Icc.mpr hu.time),hu.equation t ht v]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  dsimp
  rw [he ⟨hr.1,hr.2.trans ht.2⟩]

end Strip

end FengWangKac.Boltzmann.HSE
