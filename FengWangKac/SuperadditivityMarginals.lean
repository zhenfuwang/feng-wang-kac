import FengWangKac.Superadditivity
import FengWangKac.Pinsker
import FengWangKac.Renyi
import FengWangKac.UniformTime

/-!
# Exchangeable marginals and Corollary 1.4

The first k-particle density is a fiber integral after splitting off the first k
coordinates. Exchangeability gives the same marginal on every ordered choice
of k distinct labels. Applying superadditivity once per disjoint block gives
the entropy estimate, and Pinsker gives the L¹ estimate.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N k r : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
variable {M : Configuration k → ℝ}

/-- Reassemble two particle blocks according to an enumeration of their labels. -/
def joinBlocks (e : Fin k ⊕ Fin r ≃ Fin N) :
    (Configuration k × Configuration r) ≃ᵐ Configuration N :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin r => Velocity)).symm.trans
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl Velocity))

theorem measurePreserving_joinBlocks (e : Fin k ⊕ Fin r ≃ Fin N) :
    MeasurePreserving (joinBlocks e) :=
  (volume_preserving_arrowCongr' e (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin r => Velocity))

theorem joinBlocks_apply (e : Fin k ⊕ Fin r ≃ Fin N) (z : Configuration k × Configuration r)
    (i : Fin k ⊕ Fin r) : joinBlocks e z (e i) = Sum.elim z.1 z.2 i := by
  change Sum.elim z.1 z.2 (e.symm (e i)) = _
  rw [e.symm_apply_apply]

theorem tensorDensity_joinBlocks (e : Fin k ⊕ Fin r ≃ Fin N) (z : Configuration k × Configuration r) :
    tensorDensity f (joinBlocks e z) = tensorDensity f z.1 * tensorDensity f z.2 := by
  unfold tensorDensity
  rw [← e.prod_comp (fun i => f (joinBlocks e z i)), Fintype.prod_sum_type]
  simp only [joinBlocks_apply, Sum.elim_inl, Sum.elim_inr]

theorem jointEntropyDensity_joinBlocks (e : Fin k ⊕ Fin r ≃ Fin N) :
    jointEntropyDensity (F ∘ joinBlocks e) (tensorDensity f) (tensorDensity f) =
      entropyDensity F (tensorDensity f) ∘ joinBlocks e := by
  funext z
  simp only [jointEntropyDensity, Function.comp_apply, entropyDensity, tensorDensity_joinBlocks]

theorem EntropyPair.split (h : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k ⊕ Fin r ≃ Fin N) :
    JointEntropyPair (F ∘ joinBlocks e) (tensorDensity f) (tensorDensity f) := by
  have hp := measurePreserving_joinBlocks e
  refine ⟨hp.quasiMeasurePreserving.ae h.nonneg, (hp.integral_comp' F).trans h.mass,
    tensorDensity_pos hf.pos, tensorDensity_pos hf.pos,
    tensorDensity_mass_one hf.mass, tensorDensity_mass_one hf.mass, ?_⟩
  rw [jointEntropyDensity_joinBlocks]
  exact (hp.integrable_comp_emb (joinBlocks e).measurableEmbedding).mpr h.integrable

theorem EntropyPair.split_bound (h : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k ⊕ Fin r ≃ Fin N) :
    totalEntropy (leftMarginal (F ∘ joinBlocks e)) (tensorDensity f) +
      totalEntropy (rightMarginal (F ∘ joinBlocks e)) (tensorDensity f) ≤
      totalEntropy F (tensorDensity f) := by
  refine (h.split hf e).superadditivity.trans_eq ?_
  rw [jointEntropyDensity_joinBlocks]
  exact (measurePreserving_joinBlocks e).integral_comp' _

/-- Having marginal density M on the selected labels means equality of
integrals against all measurable tests bounded in absolute value by one. -/
def HasMarginalDensity (F : Configuration N → ℝ) (M : Configuration k → ℝ)
    (ι : Fin k ↪ Fin N) : Prop :=
  ∀ φ : Configuration k → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    (∫ V, φ (V ∘ ι) * F V) = ∫ x, φ x * M x

private theorem eq_of_tests {P : Configuration k → ℝ} (hM : Integrable M) (hP : Integrable P)
    (h : ∀ φ : Configuration k → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ x, φ x * M x) = ∫ x, φ x * P x) : M =ᵐ[volume] P := by
  let m := hM.aemeasurable
  let p := hP.aemeasurable
  let φ (x : Configuration k) : ℝ := if p.mk P x ≤ m.mk M x then 1 else -1
  have hm : Measurable φ :=
    Measurable.ite (measurableSet_le p.measurable_mk m.measurable_mk) measurable_const measurable_const
  have hb (x : Configuration k) : ‖φ x‖ ≤ 1 := by unfold φ; split <;> simp
  have he : (fun x => |M x - P x|) =ᵐ[volume] fun x => φ x * M x - φ x * P x := by
    filter_upwards [m.ae_eq_mk, p.ae_eq_mk] with x hx hy
    unfold φ
    rw [← hx, ← hy]
    split
    · next hle => simp [abs_of_nonneg (sub_nonneg.mpr hle)]
    · next hlt => rw [abs_of_neg (sub_neg.mpr (not_le.mp hlt))]; ring
  have hz : (∫ x, |M x - P x|) = 0 := by
    rw [integral_congr_ae he, integral_sub (hM.bdd_mul hm.aestronglyMeasurable ⟨1, hb⟩)
      (hP.bdd_mul hm.aestronglyMeasurable ⟨1, hb⟩), h φ hm hb, sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => abs_nonneg (M x - P x)) (hM.sub hP).abs).mp hz
  filter_upwards [ha] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

private theorem left_test {J : Configuration k × Configuration r → ℝ}
    {A : Configuration k → ℝ} {B : Configuration r → ℝ}
    (h : JointEntropyPair J A B) {φ : Configuration k → ℝ}
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ z, φ z.1 * J z) = ∫ x, φ x * leftMarginal J x := by
  have hi := h.left_pair.integrable_left.bdd_mul hm.aestronglyMeasurable ⟨1, hb⟩
  simp_rw [mul_comm (φ _)] at hi ⊢
  exact (h.integral_left_test hm.aemeasurable hi).2

theorem EntropyPair.left_marginal (h : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k ⊕ Fin r ≃ Fin N) :
    HasMarginalDensity F (leftMarginal (F ∘ joinBlocks e))
      (Function.Embedding.inl.trans e.toEmbedding) := by
  intro φ hm hb
  refine ((measurePreserving_joinBlocks e).integral_comp' _).symm.trans ?_
  have he (z : Configuration k × Configuration r) :
      joinBlocks e z ∘ (Function.Embedding.inl.trans e.toEmbedding) = z.1 := by
    funext i
    exact joinBlocks_apply e z (Sum.inl i)
  simp only [he]
  exact left_test (h.split hf e) hm hb

private theorem right_test {J : Configuration k × Configuration r → ℝ}
    {A : Configuration k → ℝ} {B : Configuration r → ℝ}
    (h : JointEntropyPair J A B) {φ : Configuration r → ℝ}
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ z, φ z.2 * J z) = ∫ y, φ y * rightMarginal J y :=
  (integral_prod_swap _).symm.trans (left_test h.swap hm hb)

/-- Removing a disjoint block preserves all marginal identities on the remaining labels. -/
theorem HasMarginalDensity.restrict_right (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (e : Fin k ⊕ Fin r ≃ Fin N) {l : ℕ}
    {P : Configuration l → ℝ} {ι : Fin l ↪ Fin r}
    (hP : HasMarginalDensity F P (ι.trans (Function.Embedding.inr.trans e.toEmbedding))) :
    HasMarginalDensity (rightMarginal (F ∘ joinBlocks e)) P ι := by
  intro φ hm hb
  have hm' : Measurable (fun Y : Configuration r => φ (Y ∘ ι)) :=
    hm.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (ι i))
  have h := (right_test (hF.split hf e) hm' (fun y => hb (y ∘ ι))).symm
  refine h.trans (Eq.trans ?_ (hP φ hm hb))
  refine Eq.trans ?_ ((measurePreserving_joinBlocks e).integral_comp' _)
  have he (z : Configuration k × Configuration r) :
      joinBlocks e z ∘ (ι.trans (Function.Embedding.inr.trans e.toEmbedding)) = z.2 ∘ ι := by
    funext i
    exact joinBlocks_apply e z (Sum.inr (ι i))
  simp only [he, Function.comp_apply]

/-- An arbitrary nonnegative number of disjoint blocks can be removed. -/
theorem common_marginal_entropy_bound (hf : PositiveDensity f) (iM : Integrable M)
    (hF : EntropyPair F (tensorDensity f)) (hM : ∀ ι, HasMarginalDensity F M ι)
    (m : ℕ) (hm : m * k ≤ N) :
    m * totalEntropy M (tensorDensity f) ≤ totalEntropy F (tensorDensity f) := by
  induction m generalizing N with
  | zero => simpa using hF.totalEntropy_nonneg
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    have hk : k ≤ N := by omega
    let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    let L := leftMarginal (F ∘ joinBlocks e)
    let R := rightMarginal (F ∘ joinBlocks e)
    have hL : M =ᵐ[volume] L := by
      refine eq_of_tests iM (hF.split hf e).left_pair.integrable_left ?_
      intro φ hφ hb
      exact (hM _ φ hφ hb).symm.trans (hF.left_marginal hf e φ hφ hb)
    have he : totalEntropy M (tensorDensity f) = totalEntropy L (tensorDensity f) := by
      apply integral_congr_ae
      filter_upwards [hL] with x hx
      simp only [entropyDensity, hx]
    have hR : ∀ ι, HasMarginalDensity R M ι :=
      fun ι => HasMarginalDensity.restrict_right hF hf e (hM _)
    have hrest := ih (hF.split hf e).right_pair hR (by omega)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (add_le_add he.le hrest).trans (hF.split_bound hf e)

/-- The first k-coordinate density. -/
def marginalDensity (hk : k ≤ N) (F : Configuration N → ℝ) : Configuration k → ℝ :=
  leftMarginal (F ∘ joinBlocks (r := N - k)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))))

/-- A density is exchangeable when every permutation of the labels preserves
it almost everywhere. -/
def ExchangeableDensity (F : Configuration N → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (fun V => F (V ∘ σ)) =ᵐ[volume] F

private theorem exists_permutation (ι κ : Fin k ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (ι i) = κ i := by
  classical
  let d := ι.toEquivRange.symm.trans κ.toEquivRange
  refine ⟨d.extendSubtype, ?_⟩
  intro i
  rw [Equiv.extendSubtype_apply_of_mem d _ (Set.mem_range_self i)]
  change (κ.toEquivRange (ι.toEquivRange.symm (ι.toEquivRange i))).val = κ i
  rw [Equiv.symm_apply_apply]
  rfl

/-- Exchangeability identifies the first marginal with every ordered selection
of k distinct particle labels. -/
theorem ExchangeableDensity.all_marginals (h : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : k ≤ N) (ι : Fin k ↪ Fin N) :
    HasMarginalDensity F (marginalDensity hk F) ι := by
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let j := Function.Embedding.inl.trans e.toEmbedding
  obtain ⟨σ, hσ⟩ := exists_permutation j ι
  have hp := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)
  intro φ hm hb
  refine Eq.trans ?_ (hF.left_marginal hf e φ hm hb)
  refine Eq.trans ?_ (hp.integral_comp' _)
  apply integral_congr_ae
  filter_upwards [h σ] with V hv
  change φ (V ∘ ι) * F V = φ ((V ∘ σ) ∘ j) * F (V ∘ σ)
  rw [hv, show (V ∘ σ) ∘ j = V ∘ ι by funext i; simp only [Function.comp_apply, hσ]]

theorem EntropyPair.marginal (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : k ≤ N) :
    EntropyPair (marginalDensity hk F) (tensorDensity f) :=
  (hF.split hf (r := N - k) (k := k)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).left_pair

/-- The exact block count yields the marginal estimate with no divisibility hypothesis. -/
theorem ExchangeableDensity.marginal_entropy (h : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : 0 < k) (hkN : k ≤ N) :
    totalEntropy (marginalDensity hkN F) (tensorDensity f) ≤
      2 * k * normalizedEntropy F (tensorDensity f) := by
  let m := N / k
  have hm : 0 < m := Nat.div_pos hkN hk
  have hblock := common_marginal_entropy_bound hf (hF.marginal hf hkN).integrable_left hF
    (h.all_marginals hF hf hkN) m (Nat.div_mul_le_self N k)
  have hm' : k ≤ m * k := by simpa using Nat.mul_le_mul_right k hm
  have hN : N ≤ m * (2 * k) := by
    have he : N % k + m * k = N := by rw [Nat.mul_comm m k]; exact Nat.mod_add_div N k
    rw [show m * (2 * k) = m * k + m * k by ring]
    exact he.symm.le.trans (Nat.add_le_add_right ((Nat.mod_lt N hk).le.trans hm') _)
  rw [totalEntropy_eq (hk.trans_le hkN)] at hblock
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < m by exact_mod_cast hm)).mp
  rw [← mul_assoc (m : ℝ)]
  exact hblock.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hF.entropy_nonneg)

/-- The first inequality of Corollary 1.4 for the actual k-coordinate integral. -/
theorem ExchangeableDensity.marginal_pinsker (h : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : 0 < k) (hkN : k ≤ N) :
    (∫ x, |marginalDensity hkN F x - tensorDensity f x|) ≤
      √(4 * k * normalizedEntropy F (tensorDensity f)) := by
  refine ((hF.marginal hf hkN).pinsker hk).trans (Real.sqrt_le_sqrt ?_)
  have hb := h.marginal_entropy hF hf hk hkN
  rw [totalEntropy_eq hk] at hb
  linarith only [hb]

/-- The second inequality of Corollary 1.4 under the finite-time entropy estimate. -/
theorem ExchangeableDensity.finiteTime_marginal (h : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : 0 < k) (hkN : k ≤ N) {C t : ℝ} (hC : 0 ≤ C)
    (hbound : normalizedEntropy F (tensorDensity f) ≤ C / N * exp (C * t * √(log N))) :
    (∫ x, |marginalDensity hkN F x - tensorDensity f x|) ≤
      2 * √C * √((k : ℝ) / N) * exp (C * t * √(log N) / 2) :=
  finiteTimeMarginalBound hC hbound (h.marginal_pinsker hF hf hk hkN)

end FengWangKac
