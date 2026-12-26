import FengWangKac.HigherMaximum

/-!
# A coupled parabolic maximum on a bounded cylinder

The top term vanishes near the lateral boundary. The other term only
needs to be bounded inside the cylinder. A maximum exceeding the stated
threshold must therefore occur at an interior velocity.
-/

noncomputable section
open Real Set Filter Metric
open scoped Topology ContDiff

namespace FengWangKac.FisherCeiling

private theorem second_nonpos_at_max {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : DifferentiableAt ℝ (deriv g) 0)
    (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! hpos
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg'.hasDerivAt).2
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hs (Ioi_mem_nhds hpos))
  have hn : ∀ᶠ y in 𝓝[>] (0:ℝ), g y ≤ g 0 := mem_nhdsWithin_of_mem_nhds hm
  obtain ⟨b, hb, hb'⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (hn.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)))).exists
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope g (show 0 < b from hb)
    hg.continuous.continuousOn hg.differentiableOn
  have h : 0 < slope (deriv g) 0 c := hd' ⟨hc.1,hc.2.trans hb'.2⟩
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at h
  have hc' : 0 < deriv g c := by
    by_contra! hn
    exact not_le.mpr h (div_nonpos_of_nonpos_of_nonneg hn hc.1.le)
  exact (not_le.mpr hc') (he.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hb'.1) (sub_nonneg.mpr (le_of_lt hb))))

private theorem local_laplacian {u f : Velocity → ℝ} {v : Velocity}
    (hu : ContDiff ℝ (1 + 1) u) (hf : ContDiff ℝ (1 + 1) f)
    (hm : ∀ᶠ w in 𝓝 v, u w - f w ≤ u v - f v) (σ : DiffusionFrame) :
    frameLaplacian σ u v ≤ frameLaplacian σ f v := by
  refine Finset.sum_le_sum fun k _ => ?_
  let γ (r : ℝ) := v + r • σ k
  have hc : ContDiff ℝ (1 + 1) γ := by unfold γ; fun_prop
  have du := (hu.comp hc).differentiable (by simp)
  have df := (hf.comp hc).differentiable (by simp)
  have du' := (hu.comp hc).deriv'.differentiable le_rfl
  have df' := (hf.comp hc).deriv'.differentiable le_rfl
  have hsub : deriv ((u ∘ γ) - (f ∘ γ)) = deriv (u ∘ γ) - deriv (f ∘ γ) :=
    funext fun x => deriv_sub (du x) (df x)
  have hmax : IsLocalMax ((u ∘ γ) - (f ∘ γ)) 0 := by
    have hx : Tendsto γ (𝓝 0) (𝓝 v) := by
      simpa [γ] using (hc.continuous.tendsto 0)
    filter_upwards [hx.eventually hm] with r hr
    simpa [γ] using hr
  have h := second_nonpos_at_max (du.sub df)
    (by rw [hsub]; exact (du' 0).sub (df' 0)) hmax
  rw [hsub, deriv_sub (du' 0) (df' 0)] at h
  exact sub_nonpos.mp h

private theorem operator_at_max {Z V : ℝ → Velocity → ℝ} {t : ℝ} {x : Velocity}
    (A : ℝ) (S : DiffusionFrame) (ht : 0 < t)
    (hz : ContDiff ℝ (1+1) (Z t)) (hv : ContDiff ℝ (1+1) (V t))
    (dz : DifferentiableAt ℝ (fun s => Z s x) t)
    (dv : DifferentiableAt ℝ (fun s => V s x) t)
    (hx : ∀ᶠ y in 𝓝 x, Z t y + A * V t y ≤ Z t x + A * V t x)
    (hs : ∀ s ∈ Icc 0 t, Z s x + A * V s x ≤ Z t x + A * V t x) :
    0 ≤ scoreOperator S 0 Z t x + A * scoreOperator S 0 V t x := by
  have htime := time_nonneg_at_max ht (dz.add (dv.const_mul A)) hs
  rw [deriv_add dz (dv.const_mul A), deriv_const_mul A dv] at htime
  have hspace := local_laplacian hz (f := fun y => -A * V t y)
    (contDiff_const.mul hv) (v := x) (by simpa using hx) S
  have hc : ContDiff ℝ (1+1) (fun _ : Velocity => -A) := contDiff_const
  have h0 : gradient (fun _ : Velocity => -A) x = 0 := by simp [gradient]
  have hl : frameLaplacian S (fun _ => -A) x = 0 := by simp [frameLaplacian,directionalSecond]
  have he (w) : frameBilinear S 0 w = 0 := by simp [frameBilinear]
  rw [frameLaplacian_mul hc hv, h0, hl, he] at hspace
  simp only [scoreOperator, he]
  linarith only [hspace, htime]

/-- The upper inequality has error proportional to K times W, and the
lower inequality dissipates W. A multiplier proportional to K leaves
a cubic bound for Z. -/
theorem cylinder_bound {Z V W : ℝ → Velocity → ℝ} {T K R B c I : ℝ}
    (σ : ℝ → Velocity → DiffusionFrame)
    (hT : 0 ≤ T) (hK : 0 < K) (hB : 0 < B) (hc : 0 < c) (hI : 0 ≤ I)
    (hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → Z t v = 0)
    (hinit : ∀ v ∈ closedBall (0 : Velocity) R, Z 0 v ≤ I * K ^ 3)
    (hb : ∀ t ∈ Icc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, V t v ∈ Icc 0 (K^2))
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, 0 < Z t v →
      scoreOperator (σ t v) 0 Z t v ≤ B * K * W t v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R,
      scoreOperator (σ t v) 0 V t v ≤ -(2*c) * W t v + 16 * π * K ^ 3)
    (v : Velocity) (hvR : ‖v‖ ≤ R) :
    Z T v ≤ (max I ((B+1)/(2*c) * (16*π)) + (B+1)/(2*c)) * K ^ 3 := by
  let A := (B+1)/(2*c)
  let M := max I (A * (16*π))
  have ha : 0 < A := by unfold A; positivity
  have hi : I ≤ M := le_max_left _ _
  have hd : A * (16*π) ≤ M := le_max_right _ _
  let F := fun z : ℝ × Velocity => Z z.1 z.2 + (A*K) * V z.1 z.2
  have hf : ContinuousOn F (Ici 0 ×ˢ univ) := hz.add (continuousOn_const.mul hv)
  have hmem : v ∈ closedBall (0 : Velocity) R := by simpa using hvR
  have hTv : (T,v) ∈ Icc 0 T ×ˢ closedBall (0 : Velocity) R :=
    ⟨⟨hT,le_rfl⟩,hmem⟩
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Velocity) R)
  obtain ⟨⟨t,x⟩, ⟨ht,hx⟩,hm⟩ := hcompact.exists_isMaxOn ⟨_,hTv⟩
    (hf.mono fun _ h => ⟨h.1.1,mem_univ _⟩)
  by_contra! h
  have hp : (M+A)*K^3 < Z t x + (A*K)*V t x :=
    h.trans_le ((le_add_of_nonneg_right (mul_nonneg (mul_pos ha hK).le
      (hb T hTv.1 v hmem).1)).trans (hm hTv))
  have hbig : M*K^3 < Z t x := by
    linarith only [hp,mul_le_mul_of_nonneg_left (hb t ht x hx).2 (mul_pos ha hK).le]
  have hpos : 0 < Z t x := (mul_nonneg (hI.trans hi) (pow_nonneg hK.le 3)).trans_lt hbig
  have hx' : ‖x‖ < R := lt_of_not_ge fun hn => hpos.ne' (hsupp t ht x hn)
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun he => by
    change 0 = t at he
    subst t
    exact hbig.not_ge ((hinit x hx).trans (mul_le_mul_of_nonneg_right hi (by positivity))))
  have ht' : t ∈ Ioc 0 T := ⟨ht₀,ht.2⟩
  obtain ⟨dz,dv⟩ := htime t ht₀ x
  have hm' : 0 ≤ scoreOperator (σ t x) 0 Z t x +
      A*K * scoreOperator (σ t x) 0 V t x := by
    apply operator_at_max _ _ ht₀ (hspace t ht₀).1 (hspace t ht₀).2 dz dv
    · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
      exact hm (show (t,y) ∈ Icc 0 T ×ˢ closedBall (0 : Velocity) R from
        ⟨ht,by simpa using hy.le⟩)
    · intro s hs
      exact hm (show (s,x) ∈ Icc 0 T ×ˢ closedBall (0 : Velocity) R from
        ⟨⟨hs.1,hs.2.trans ht.2⟩,hx⟩)
  have hsum := hm'.trans (add_le_add (htop t ht' x hx hpos)
    (mul_le_mul_of_nonneg_left (hlow t ht' x hx) (mul_pos ha hK).le))
  have hae : A * (2*c) = B+1 := div_mul_cancel₀ _ (by positivity)
  have hw : W t x ≤ A * (16*π) * K ^ 3 := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [hsum, congrArg (fun z => z * K * W t x) hae]
  exact hbig.not_ge ((hle t ht' x).trans
    (hw.trans (mul_le_mul_of_nonneg_right hd (by positivity))))

end FengWangKac.FisherCeiling
