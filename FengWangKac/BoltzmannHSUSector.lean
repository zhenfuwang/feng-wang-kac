import FengWangKac.BoltzmannHSUGeometry

/-! # The gain operator on small caps and sectors -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def reverse (p : Encounter) : Encounter := (p.1,-p.2)

theorem reverse_preserving : MeasurePreserving reverse impacts impacts :=
  (MeasurePreserving.id volume).prod antipodal

theorem Cost.reverse {h : Encounter → ℝ} (hh : Cost h B) : Cost (h ∘ HSU.reverse) B := by
  have he := integral_map (μ := impacts) (φ := HSU.reverse)
    reverse_preserving.measurable.aemeasurable hh.meas.aestronglyMeasurable
  rw [reverse_preserving.map_eq] at he
  refine ⟨hh.meas.comp reverse_preserving.measurable,fun _ => hh.pos _,?_,he.symm.trans_le hh.bound⟩
  exact (reverse_preserving.integrable_comp hh.int.aestronglyMeasurable).mpr hh.int

def line (g : Velocity → ℝ) (x : Velocity) : ℝ := (1 + ‖x‖) * g x

theorem Finite.line_meas (hf : Finite f) : Measurable (line f) :=
  (measurable_const.add measurable_id.norm).mul hf.meas

theorem Finite.line_pos (hf : Finite f) (v : Velocity) : 0 ≤ line f v :=
  mul_nonneg (by positivity) (hf.pos _)

theorem Finite.line_int (hf : Finite f) : Integrable (line f) := by
  refine (hf.density.add hf.first_int).congr (ae_of_all _ fun v => ?_)
  simp only [line,first,Pi.add_apply]
  ring

def wide (g : Velocity → ℝ) (p : Encounter) : ℝ := line g p.1

def narrow (v : Velocity) (δ : ℝ) (g : Velocity → ℝ) (p : Encounter) : ℝ :=
  line g p.1 * rim δ (dot (north (v-p.1)) p.2)

theorem wide_cost (hg : Finite g) (hi : (∫ w, line g w) ≤ B) :
    Cost (wide g) (4*π * B) := by
  refine ⟨hg.line_meas.comp measurable_fst,fun _ => hg.line_pos _,
    hg.line_int.comp_fst surface,?_⟩
  unfold wide
  rw [integral_fun_fst,surface_mass,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem narrow_meas (v : Velocity) (δ : ℝ) (hg : Finite g) : Measurable (narrow v δ g) := by
  have h₁ : Measurable (fun p : Encounter => (north (v - p.1) : Velocity)) :=
    measurable_subtype_coe.comp (north_meas.comp (measurable_const.sub measurable_fst))
  have h₂ : Measurable (fun p : Encounter => (p.2 : Velocity)) :=
    measurable_subtype_coe.comp measurable_snd
  have hm := ((continuous_fst.inner (𝕜 := ℝ) continuous_snd) :
    Continuous (fun q : Pair => ⟪q.1,q.2⟫_ℝ)).measurable.comp (h₁.prodMk h₂)
  exact (hg.line_meas.comp measurable_fst).mul ((rim_meas δ).comp hm)

theorem narrow_cost (v : Velocity) (hg : Finite g) (hi : (∫ w, line g w) ≤ B)
    (hε : 0 ≤ ε) (hc : ∀ e : Direction, (∫ σ, rim δ (dot e σ) ∂surface) ≤ ε) :
    Cost (narrow v δ g) (ε * B) := by
  have hm := narrow_meas v δ hg
  have hp : ∀ p, 0 ≤ narrow v δ g p := fun p =>
    mul_nonneg (hg.line_pos _) (rim_bound _ _).1
  have hj : Integrable (narrow v δ g) impacts := by
    refine (hg.line_int.comp_fst surface).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (hp p)]
    exact mul_le_of_le_one_right (hg.line_pos _) (rim_bound _ _).2
  refine ⟨hm,hp,hj,?_⟩
  rw [integral_prod _ hj]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi hε)
  rw [← integral_const_mul]
  refine integral_mono hj.integral_prod_left (hg.line_int.const_mul ε) fun w => ?_
  simp only [narrow,integral_const_mul]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hc _) (hg.line_pos _)

def trunc (K : ℝ) (g : Velocity → ℝ) (v : Velocity) := if K ≤ g v then g v else 0

theorem Finite.trunc (hg : Finite g) (K : ℝ) : Finite (HSU.trunc K g) := by
  let S := {v | K ≤ g v}
  have hs : MeasurableSet S := hg.meas measurableSet_Ici
  refine ⟨hg.meas.indicator hs,fun v => ?_,hg.density.indicator hs,?_⟩
  · unfold HSU.trunc
    split
    · exact hg.pos _
    exact le_rfl
  refine (hg.first_int.indicator hs).congr (ae_of_all _ fun v => ?_)
  by_cases h : K ≤ g v
  · rw [indicator_of_mem (show v ∈ S from h)]
    simp only [first,HSU.trunc,if_pos h]
  rw [indicator_of_notMem (show v ∉ S from h)]
  simp only [first,HSU.trunc,if_neg h,zero_mul]

theorem spread_eq (h : Encounter → ℝ) (hc : δ ≤ 1 + cosine (v,w) σ) :
    spread v δ h (w,σ) = h (partner v w σ,σ) :=
  indicator_of_mem (show (w,σ) ∈ sector v δ from hc) _

theorem partner_neg (v w : Velocity) (σ : Direction) :
    partner v w (-σ) = (outgoing (v,w) σ).1 := by
  have he : ((-σ : Direction) : Velocity) = -(σ : Velocity) := rfl
  simp [partner,outgoing,assemble,he,sub_eq_add_neg]

theorem cosine_neg (p : Pair) (σ : Direction) : cosine p (-σ) = -cosine p σ := by
  change ⟪(incoming p : Velocity),-(σ : Velocity)⟫_ℝ = _
  rw [inner_neg_right]
  rfl

end FengWangKac.Boltzmann.HSU
