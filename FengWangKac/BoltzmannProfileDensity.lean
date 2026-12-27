import FengWangKac.BoltzmannProfile

/-! # Identification of both marginal densities and the mutual information -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

theorem reference_ae (hf : PositiveDensity f) {p : Velocity → Prop} :
    (∀ᵐ v ∂reference hf, p v) ↔ ∀ᵐ v ∂volume, p v := by
  change (∀ᵐ v ∂weighted volume f, p v) ↔ _
  rw [weighted,ae_withDensity_iff' hf.integrable.aemeasurable.ennreal_ofReal]
  exact ⟨fun h => h.mono fun v hv => hv (ENNReal.ofReal_pos.mpr (hf.pos v)).ne',
    fun h => h.mono fun _ hv _ => hv⟩

theorem single_change (hf : PositiveDensity f) (a g : Velocity → ℝ) :
    (∫ v, a v * g v ∂reference hf) = ∫ v, singleDensity f a v * g v := by
  rw [hf.integral_law]
  simp only [singleDensity,mul_comm _ (f _),mul_assoc]

theorem pair_change (hf : PositiveDensity f) (b g : Pair → ℝ) :
    (∫ p, b p * g p ∂pairReference hf) = ∫ p, pairDensity f b p * g p := by
  rw [pairReference_integral]
  simp only [pairDensity,mul_assoc]

namespace Profile

theorem single_mass (h : Profile F hf a b) : (∫ x, singleDensity f a x) = 1 := by
  simpa using (single_change hf a (fun _ => 1)).symm.trans (by simpa using h.mass)

theorem pair_mass (h : Profile F hf a b) : (∫ x, pairDensity f b x) = 1 := by
  simpa using (pair_change hf b (fun _ => 1)).symm.trans (by simpa using h.toTwoLabels.mass_pair)

theorem single_int (h : Profile F hf a b) : Integrable (singleDensity f a) :=
  Integrable.of_integral_ne_zero (h.single_mass.trans_ne one_ne_zero)

theorem pair_int (h : Profile F hf a b) : Integrable (pairDensity f b) :=
  Integrable.of_integral_ne_zero (h.pair_mass.trans_ne one_ne_zero)

theorem single_nonneg (h : Profile F hf a b) (v : Velocity) : 0 ≤ singleDensity f a v :=
  mul_nonneg (hf.pos _).le (h.na _)

theorem pair_nonneg (h : Profile F hf a b) (p : Pair) : 0 ≤ pairDensity f b p :=
  mul_nonneg (product_pos hf _).le (h.nb _)

theorem pair_swap (h : Profile F hf a b) (p : Pair) :
    pairDensity f b p.swap = pairDensity f b p := by
  rw [pairDensity,product_swap,pairDensity]
  exact congrArg (product f f p * ·) (h.symm p.2 p.1)

theorem marginals (h : Profile F hf a b) :
    ∀ᵐ v ∂volume, (∫ w, pairDensity f b (v,w)) = singleDensity f a v ∧
      (∫ w, pairDensity f b (w,v)) = singleDensity f a v := by
  filter_upwards [(reference_ae hf).mp (h.toLabelTests.marginal h.count)] with v hv
  have he : (∫ w, pairDensity f b (v,w)) = singleDensity f a v := by
    rw [singleDensity,← hv,hf.integral_law,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [pairDensity,product]
    ring
  exact ⟨he,(integral_congr_ae (ae_of_all _ fun w => h.pair_swap (v,w))).trans he⟩

theorem support (h : Profile F hf a b) :
    ∀ᵐ p ∂volume, 0 < pairDensity f b p →
      0 < product (singleDensity f a) (singleDensity f a) p := by
  filter_upwards [(pairReference_ae hf).mp h.toTwoLabels.zeros] with p hp hq
  have hz : a p.1 * a p.2 ≠ 0 := by
    intro he
    exact hq.ne' (by rw [pairDensity,hp he,mul_zero])
  have hs := lt_of_le_of_ne (mul_nonneg (h.na p.1) (h.na p.2)) hz.symm
  simp only [product,singleDensity]
  rw [mul_mul_mul_comm]
  exact mul_pos (product_pos hf p) hs

theorem mutual_information (h : Profile F hf a b) :
    let q := pairDensity f b
    let g := singleDensity f a
    Integrable (fun p => q p * log (q p / product g g p)) ∧
      (∫ p, q p * log (q p / product g g p)) = pairExcess F f := by
  intro q g
  have he (p : Pair) : q p * log (q p / product g g p) =
      product f f p * ell (b p) (product a a p) + q p - product g g p := by
    have hp : product g g p = product f f p * product a a p :=
      mul_mul_mul_comm (f p.1) (a p.1) (f p.2) (a p.2)
    rw [hp,show q p = product f f p * b p from rfl,mul_div_mul_left _ _
      (product_pos hf p).ne',ell]
    ring
  have hi := (pairReference_integrable hf _).mp h.information.1
  have hv : Integrable (product g g) := h.single_int.mul_prod h.single_int
  have hm : (∫ p, product g g p) = 1 := by
    change (∫ p : Pair, singleDensity f a p.1 * singleDensity f a p.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul,h.single_mass,one_mul]
  simp_rw [he]
  refine ⟨(hi.add h.pair_int).sub hv,?_⟩
  rw [integral_sub (hi.add'' h.pair_int) hv,integral_add hi h.pair_int,hm,h.pair_mass,
    ← pairReference_integral hf,h.information.2,add_sub_cancel_right]

end Profile
end FengWangKac.Boltzmann
