import FengWangKac.SharpCommonTracePath
import FengWangKac.SharpSobolevTransfer

/-! # All orders of common-translation regularity under weak initial log derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

open Common HigherBernstein

/-- All orders and moment exponents hold on one representative, up to both
endpoints of the time interval. The constants precede the choice of datum,
particle number, radius and solution. -/
theorem smder_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ c > (0:ℝ), ∃ M > (0:ℝ),
    ∃ (A : {I : Word // 0 < I.length} → Ici (1:ℝ) → ℝ)
      (B : Word → Fin 3 → Ici (1:ℝ) → ℝ),
      (∀ I r, 0 < A I r) ∧ (∀ I i r, 0 < B I i r) ∧
      ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
      ∀ {n : ℕ} (hn : 1 ≤ n) {h : ℝ}, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
      ∀ {P : ℝ → Configuration n → ℝ}, IsWeakKacSolution P →
        P 0 =ᵐ[volume] tensorDensity (Sharp.smooth h (u 0)) →
        ∃ g, FirstRegular hn P g ∧ ∀ t ∈ Icc 0 T,
          let ρ := Sharp.smooth h (u t)
          let s := fun v => g t v + ρ v
          let φ := fun v => logGradient s v - logGradient ρ v
          Tail s c M ∧
          (∀ I r, LogMoments s ρ h I.val r.val (A I r)) ∧
          (∀ I i r, Moment s (fun v =>
            h^(I.length+1) * partialD I (fun w => φ w i) v) r.val (B I i r)) := by
  obtain ⟨l,hl,U,hU,G,_,H,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨p,hp,M,hM,hp'⟩ := powers_of_sobolev hL hJ hK hT
  obtain ⟨ha,hb,hc,hm⟩ := common_constants hl hU hp.1 hM
  choose A hA h₁ using fun (I : {I : Word // 0 < I.length}) (r : Ici (1:ℝ)) =>
    trace_moments ha hb G H hc hm I.val I.property r.property
  choose B hB h₂ using fun (I : Word) (i : Fin 3) (r : Ici (1:ℝ)) =>
    TraceSample.relative_score ha hb G H hc hm I i (r.val + 1)
      (lt_add_of_pos_left _ (zero_lt_one.trans_le (show 1 ≤ r.val from r.property)))
  refine ⟨_,hc,_,hm,A,fun I i r => B I i r + commonTail l U M,hA,
    fun I i r => add_pos (hB I i r) hm,?_⟩
  intro u hi hu
  have hv := hu.complete
  have h₀ : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have d := hd u (hi.control h₀ hL hJ hK) hv.trajectory hv.smooth hv.norms
  intro n hn ε hε hε' hs P hP hstart
  obtain ⟨g,hg,hsample⟩ := trace_samples d ht hn hε hε' hs hp.1 (hp' u hi hu).1 hP hstart
  refine ⟨g,hg,?_⟩
  intro t htime
  obtain ⟨x,hx,hy,hz⟩ := hsample t htime
  dsimp only
  rw [← hz,← hy,← hx]
  exact ⟨x.tail,fun I r => h₁ I r x,fun I i r =>
    (h₂ I i r x).reduce r.property hc (fun v => (x.positive v).le)
      x.sum_smooth.continuous.measurable x.tail⟩

end FengWangKac.Sharp
