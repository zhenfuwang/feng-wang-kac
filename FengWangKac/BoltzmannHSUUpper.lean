import FengWangKac.BoltzmannHSUDrift
import FengWangKac.BoltzmannHSEGlobal

/-! # Pointwise Gaussian upper bounds uniform over finite hard-sphere strips -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem strip_peak (n : ℕ) (hd : 0 ≤ d) (hu : HSE.Strip u T C a E) :
    ∃ M ≥ (0:ℝ), (∀ t ∈ Icc 0 T, ∀ v, loaded n d (u t) v ≤ M) ∧
      ∀ L, (∀ t ∈ Icc 0 T, ∀ v, loaded n d (u t) v ≤ L) → M ≤ L := by
  let S := {x : ℝ | ∃ t ∈ Icc 0 T, ∃ v, loaded n d (u t) v = x}
  obtain ⟨_,_,hg⟩ := hu.curve
  have hC := hu.upper_pos
  have ha := hu.decay
  have hb : BddAbove S := by
    refine ⟨(1+d/(a/2))^n * C,?_⟩
    rintro _ ⟨t,ht,v,rfl⟩
    refine (loaded_bound n hd (hg.bounds t ht) v).trans ?_
    unfold bell
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (half_pos ha).le (sq_nonneg ‖v‖)])
  have h₀ : loaded n d (u 0) 0 ∈ S := ⟨0,left_mem_Icc.mpr hu.time,0,rfl⟩
  have hp := (hu.kinetic 0 (left_mem_Icc.mpr hu.time)).nonneg 0
  refine ⟨sSup S,(mul_nonneg (load_pos _ hd _).le hp).trans (le_csSup hb h₀),?_,?_⟩
  · exact fun t ht v => le_csSup hb ⟨t,ht,v,rfl⟩
  intro L hL
  apply csSup_le ⟨_,h₀⟩
  rintro _ ⟨t,ht,v,rfl⟩
  exact hL t ht v

theorem initial_peak (n : ℕ) (hd : d ∈ Ioc (0:ℝ) a) (hf : TwoGaussians f c C a A)
    (v : Velocity) : loaded n d f v ≤ C := by
  apply (mul_le_mul (load_exp n hd.1.le v) (hf.upper v) (hf.pos v).le (exp_pos _).le).trans
  unfold bell
  rw [mul_left_comm,← exp_add]
  refine mul_le_of_le_one_right hf.upper_pos.le (exp_le_one_iff.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ‖v‖)]

theorem loaded_strip (n : ℕ) {C' a' : ℝ} (hd : d ∈ Ioc (0:ℝ) a)
    (hf : TwoGaussians f c C a A) (hD : 0 < D)
    (hu : HSE.Strip u T C' a' E) (h₀ : u 0 = f)
    (hh : ∀ t ∈ Icc 0 T, ∀ M, (∀ v, loaded n d (u t) v ≤ M) → ∀ v,
      D + M/2 ≤ loaded n d (u t) v → load n d v * Q sphereRate (u t) (u t) v ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ v, loaded n d (u t) v ≤ 2*(C+D+1) := by
  obtain ⟨M,hM,hpeak,hle⟩ := strip_peak n hd.1.le hu
  let x := C + D + M/2
  have h : M ≤ x + 1 := by
    apply hle
    intro t ht v
    let F (s : ℝ) := loaded n d (u s) v
    let J (s : ℝ) := load n d v * Q sphereRate (u s) (u s) v
    have hi : IntervalIntegrable J volume 0 T := (hu.interval v).const_mul _
    have he : ∀ s ∈ Icc 0 T, F s = F 0 + ∫ r in (0:ℝ)..s, J r := by
      intro s hs
      unfold F J loaded
      rw [hu.equation s hs v,mul_add,intervalIntegral.integral_const_mul]
    have hx : F 0 ≤ x := by
      unfold F x
      rw [h₀]
      linarith only [initial_peak n hd hf v,hD,hM]
    apply (no_cross hu.time hi he hx (lt_add_one x) _ t ht).le
    intro s hs h
    apply hh s hs M (hpeak _ hs) v
    exact le_trans (by unfold x; linarith only [hf.upper_pos]) h.1
  intro t ht v
  apply (hpeak t ht v).trans
  unfold x at h
  linarith only [h]

/-- A single Gaussian upper envelope, independent of both the local
Gaussian bounds and the stopping time. -/
theorem upper_estimate (hf : TwoGaussians f c C a A) (E : ℝ) :
    ∃ C' > (0:ℝ), ∃ a' > (0:ℝ), HSE.UpperEstimate f E C' a' := by
  obtain ⟨b,hb,D,hD,h⟩ := uniform_drift hf E
  have hC := hf.upper_pos
  refine ⟨2*(C+D+1),by positivity,b,hb.1,?_⟩
  intro T C' a' u hu h₀ t ht v
  have hn (n : ℕ) : loaded n b (u t) v ≤ 2*(C+D+1) :=
    loaded_strip n hb hf hD hu h₀ (fun s hs => h T C' a' u hu h₀ s hs n) t ht v
  have hi : Tendsto (fun n => loaded n b (u t) v) atTop (𝓝 (exp (b*‖v‖^2) * u t v)) :=
    (poly_limit _).mul tendsto_const_nhds
  have he := le_of_tendsto' hi hn
  apply le_of_mul_le_mul_left _ (exp_pos (b*‖v‖^2))
  refine he.trans_eq ?_
  unfold bell
  rw [mul_left_comm,← exp_add]
  simp

theorem global_upper (hf : TwoGaussians f c C a A) (hm : Measurable f) (hk : KineticBound f E) :
    ∃ C' > (0:ℝ), ∃ a' > (0:ℝ), ∃ u, u 0 = f ∧ ∀ T, 0 ≤ T → HSE.Strip u T C' a' E := by
  obtain ⟨C',hC,a',ha,he⟩ := upper_estimate hf E
  exact ⟨C',hC,a',ha,he.global hC ha hf hm hk⟩

/-- Uniform upper Gaussian envelope for a global evolution from the
given initial density. This result uses neither asymptotic stability
nor an externally supplied global solution. -/
theorem evolution_upper (hf : TwoGaussians f c C a A) (hm : Measurable f) (hk : KineticBound f E) :
    ∃ u, u 0 = f ∧ SphereEvolution u E ∧ ∃ C' > (0:ℝ), ∃ a' > (0:ℝ),
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ bell C' a' v := by
  obtain ⟨C',hC,a',ha,u,h₀,hu⟩ := global_upper hf hm hk
  exact ⟨u,h₀,HSE.evolution hu,C',hC,a',ha,fun t ht => (hu t ht).upper t (right_mem_Icc.mpr ht)⟩

end FengWangKac.Boltzmann.HSU
