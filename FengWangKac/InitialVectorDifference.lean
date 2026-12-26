import FengWangKac.InitialVectorDifferenceMaximum
import FengWangKac.InitialVectorDifferenceRecover
import FengWangKac.InitialSharpDifference

/-!
# Short-time propagation of a continuous initial Hessian envelope

The rough local curvature bound is used only on the spatial boundary
of the comparison cylinder. The result at its center is independent of
that bound. The positive minimum of the initial envelope on a fixed ball
makes the comparison radius and time window uniform over all centers.
-/

noncomputable section
open Real Set Metric
open Finset (sum_le_sum sum_const card_univ)
open scoped ContDiff

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
  {R T D K : ℝ} {J : Velocity → ℝ}

private theorem energy_bound (t : ℝ) (x h : Velocity)
    (hd : ∀ i, Differentiable ℝ (g i t))
    (hg : ∀ i, Differentiable ℝ (gradient (g i t)))
    (hb : ∀ i z, z ∈ closedBall x ‖h‖ → ‖fderiv ℝ (gradient (g i t)) z‖ ≤ K) :
    energy g t x h ≤ (Fintype.card ι : ℝ) * K^2 * ‖h‖^4 := by
  calc
    _ ≤ ∑ _i : ι, (K * ‖h‖ ^ 2)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (InitialSharp.second_difference_bound (hd i) x h (fun z _ => hg i z) (hb i)) 2
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

private theorem envelope_local (hR : 0 < R) (hJ : Continuous J) (hpos : ∀ x, 0 < J x) :
    ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ y : Velocity, ‖y‖ ≤ R → m ≤ J y ∧ J y ≤ M ∧
      ∀ x h : Velocity, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ →
        ∀ z ∈ closedBall x ‖h‖, J z ≤ 2 * J y := by
  let W := closedBall (0 : Velocity) (R+1)
  have hc : IsCompact W := isCompact_closedBall _ _
  have hn : W.Nonempty := ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨a,_,ha⟩ := hc.exists_isMinOn hn hJ.continuousOn
  obtain ⟨b,_,hb⟩ := hc.exists_isMaxOn hn hJ.continuousOn
  have hu := hc.uniformContinuousOn_of_continuous hJ.continuousOn
  obtain ⟨δ,hδ,hb'⟩ := Metric.uniformContinuousOn_iff_le.mp hu _ (hpos a)
  let ρ := min 1 δ / 2
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ + ρ ≤ min 1 δ := by unfold ρ; exact le_of_eq (add_halves _)
  have hr₁ := hr'.trans (min_le_left _ _)
  refine ⟨J a,hpos a,J b,hpos b,ρ,hr,by linarith only [hr₁,hr],?_⟩
  intro y hy
  have hy' : y ∈ W := by
    unfold W
    rw [mem_closedBall,dist_zero_right]
    exact hy.trans (le_add_of_nonneg_right zero_le_one)
  have hm : J a ≤ J y := ha hy'
  refine ⟨hm,hb hy',?_⟩
  intro x h hx hh z hz
  rw [mem_closedBall] at hz
  have hd : dist z y ≤ min 1 δ := by
    rw [← dist_eq_norm] at hx
    exact (dist_triangle z x y).trans ((add_le_add (hz.trans hh) hx).trans hr')
  have hz' : z ∈ W := by
    refine (dist_triangle z y 0).trans ?_
    rw [dist_zero_right,add_comm R]
    exact add_le_add (hd.trans (min_le_left _ _)) hy
  have he := hb' z hz' y hy' (hd.trans (min_le_right _ _))
  rw [Real.dist_eq] at he
  linarith only [hm,(abs_le.mp he).2]

/-- A local upper trace for every component of the system. -/
theorem propagate (hR : 0 < R) (hT : 0 < T) (hD : 0 < D) (_hK : 0 ≤ K)
    (hJ : Continuous J) (hpos : ∀ x, 0 < J x)
    (hcont : ∀ i, ContinuousOn (Function.uncurry (g i)) (Ici 0 ×ˢ univ))
    (hs : ∀ i t, 0 < t → ContDiff ℝ ∞ (g i t))
    (hd : ∀ i t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => g i s v) t)
    (hi : ∀ i, Differentiable ℝ (g i 0))
    (hg : ∀ i, Differentiable ℝ (gradient (g i 0)))
    (h₀ : ∀ i x, ‖fderiv ℝ (gradient (g i 0)) x‖ ≤ J x)
    (hb : ∀ t ∈ Ioc 0 T, ∀ i x, ‖x‖ ≤ R+1+1 → ‖fderiv ℝ (gradient (g i t)) x‖ ≤ K)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x h : Velocity, ‖x‖ ≤ R+1 → ‖h‖ ≤ 1 → ComparisonData g D t x h) :
    ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ → ∀ x, ‖x‖ ≤ R →
      ∀ p : Velocity, ‖p‖ = 1 → ∀ i, |directionalSecond (g i t) x p| ≤
        2 * ((Fintype.card ι : ℝ) + 1) * J x := by
  obtain ⟨m,hm,M,hM,ρ,hρ,hρ₁,hJ'⟩ := envelope_local hR hJ hpos
  let n := (Fintype.card ι : ℝ)
  let B := n * K^2 / ρ^2
  let L := D + 10*B*D + (12*(n * (2*M)^2+1)+50*B)*D + 1
  have hn : 0 ≤ n := by unfold n; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min T (min 1 (m^2)/L),by positivity,?_⟩
  intro s hs₀ hst y hy p hp i
  obtain ⟨hst',ht⟩ := le_min_iff.mp hst
  obtain ⟨hLT,hLm⟩ := le_min_iff.mp ((le_div_iff₀' hL).mp ht)
  obtain ⟨hmy,hyM,hy'⟩ := hJ' y hy
  have hJy := hpos y
  let A := n * (2 * J y)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hAM : A ≤ n * (2*M)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hyM zero_le_two) 2) hn
  have hbig : D + 10*B*D + (12*(A+1)+50*B)*D < L := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hAM hD.le]
  have h₁ (x : Velocity) (hx : ‖x-y‖ ≤ ρ) : ‖x‖ ≤ R+1 := by
    linarith only [norm_sub_norm_le x y,hx,hy,hρ₁]
  have hf (j t) (ht : 0 < t) : ContDiff ℝ (1+1) (g j t) :=
    (hs j t ht).of_le (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have htime (j t) (ht : 0 < t) (x k : Velocity) :
      DifferentiableAt ℝ (fun r => diff (g j r) x k) t :=
    ((hd j t ht (x+k)).add (hd j t ht (x-k))).sub ((hd j t ht x).const_mul 2)
  have hinit (x k : Velocity) (hx : ‖x-y‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
      energy g 0 x k ≤ A * ‖k‖^4 :=
    energy_bound 0 x k hi hg (fun j z hz => (h₀ j z).trans (hy' x k hx hk z hz))
  have h₂ (t : ℝ) (ht : t ∈ Ioc 0 s) (x k : Velocity)
      (hx : ‖x-y‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
      energy g t x k ≤ B * ρ^2 * ‖k‖^4 := by
    rw [show B * ρ^2 = n * K^2 from div_mul_cancel₀ _ (by positivity)]
    refine energy_bound t x k (fun j => (hs j t ht.1).differentiable (by simp))
      (fun j => (Bernstein.smooth_gradient (hs j t ht.1)).differentiable (by simp)) ?_
    intro j z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hb t ⟨ht.1,ht.2.trans hst'⟩ j z
      (by linarith only [norm_sub_norm_le z x,hz,hk,hρ₁,h₁ x hx])
  have hC : A + L*s ≤ (2 * (n+1) * J y)^2 := by
    unfold A
    linarith only [hLm, pow_le_pow_left₀ hm.le hmy 2, sq_nonneg (n * J y),
      mul_nonneg hn (sq_nonneg (J y)),sq_nonneg (J y)]
  refine recover (fun j => hs j s hs₀) hρ hp (by positivity : 0 < 2 * (n+1) * J y) hC
    (B := B) ?_ i
  exact compare hcont hf htime hA hB hL hs₀ hLT hρ hρ₁ hbig hinit h₂
    (fun t ht x k hx hk => hc t ⟨ht.1,ht.2.trans hst'⟩ x k (h₁ x hx) (hk.trans hρ₁))

end FengWangKac.InitialVectorDifference
