import FengWangKac.BoltzmannHSULoss

/-! # Dissipation at a hypothetical weighted maximum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem blast_transfer (n : ℕ) (hd : 0 ≤ d) (hf : Finite f) (v : Velocity) (p : Encounter) :
    load n d v * blast v f p ≤ blast v (loaded n d f) p := by
  have h : load n d v ≤ load n d (partner v p.1 (-p.2)) * load n d (partner v p.1 p.2) := by
    rw [partner_neg]
    exact load_transfer n hd (v,p.1) p.2
  have h' := mul_le_mul_of_nonneg_right h (blast_pos v hf p)
  apply h'.trans_eq
  unfold blast loaded
  ring

theorem blast_integral (n : ℕ) (hd : 0 ≤ d) (hf : Finite f)
    (h : Cost (blast v (loaded n d f)) B) :
    Cost (fun p => load n d v * blast v f p) B :=
  h.mono (measurable_const.mul (blast_meas v hf))
    (fun p => mul_nonneg (load_pos n hd v).le (blast_pos v hf p)) (blast_transfer n hd hf v)

theorem drift_eq (hd : 0 ≤ d) (hf : Finite f)
    (h : Cost (blast v (loaded n d f)) B) :
    4*π * (load n d v * Q sphereRate f f v) =
      (∫ p, load n d v * blast v f p ∂impacts) -
      4*π * (loaded n d f v * frequency f v) := by
  have hi := (blast_integral n hd hf h).int
  have hj := (hf.cross_int v).const_mul (loaded n d f v)
  have hj' := hj.comp_fst surface
  have he : (∫ p : Encounter, loaded n d f v * cross f v p.1 ∂impacts) =
      4*π * (loaded n d f v * frequency f v) := by
    rw [integral_fun_fst (fun w => loaded n d f v * cross f v w),surface_mass,
      smul_eq_mul,integral_const_mul]
    rfl
  rw [← he,← integral_sub hi hj',
    integral_prod (fun p => load n d v * blast v f p - loaded n d f v * cross f v p.1)
      (hi.sub hj'),Q_eq,← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [sphereRate,hardSphere_rate,blast,partner_neg,cross,loaded]
  unfold partner
  field_simp

theorem drift_nonpos (hd : 0 ≤ d) (hf : Finite f) (hη : 0 < η)
    (hl : η * (1+‖v‖) ≤ frequency f v)
    (hg : Cost (blast v (loaded n d f)) ((4*π) * (1+‖v‖) * (D + η/2 * M)))
    (hh : D/η + M/2 ≤ loaded n d f v) :
    load n d v * Q sphereRate f f v ≤ 0 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*π by positivity)
  rw [drift_eq hd hf hg,mul_zero,sub_nonpos]
  have hp : 0 ≤ loaded n d f v := mul_nonneg (load_pos n hd v).le (hf.pos _)
  refine (blast_integral _ hd hf hg).bound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hp)
  have hk : D + η/2 * M ≤ loaded n d f v * η := by
    linarith only [(div_le_iff₀ hη).mp (le_sub_iff_add_le.mpr hh)]
  linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1+‖v‖)]

/-- On every finite strip, the loaded density has nonpositive source
whenever its value is at least a fixed constant plus half of any
bound on that time slice. All constants are independent of the degree. -/
theorem uniform_drift (hf : TwoGaussians f c C a A) (E : ℝ) :
    ∃ b ∈ Ioc (0:ℝ) a, ∃ D > (0:ℝ), ∀ T C' a' u, HSE.Strip u T C' a' E → u 0 = f →
      ∀ t ∈ Icc 0 T, ∀ n M, (∀ v, loaded n b (u t) v ≤ M) → ∀ v,
      D + M/2 ≤ loaded n b (u t) v → load n b v * Q sphereRate (u t) (u t) v ≤ 0 := by
  obtain ⟨η,hη,hl⟩ := uniform_frequency hf E
  obtain ⟨b,hb,D,hD,hg⟩ := uniform_blast hf E (half_pos hη)
  refine ⟨b,hb,D/η,by positivity,?_⟩
  intro T C' a' u hu h₀ t ht n M hi v
  have he := finite_base (hu.kinetic t ht) (hu.slice t)
  exact drift_nonpos hb.1.le he hη (hl T C' a' u hu h₀ t ht v) (hg T C' a' u hu h₀ t ht n M hi v)

end FengWangKac.Boltzmann.HSU
