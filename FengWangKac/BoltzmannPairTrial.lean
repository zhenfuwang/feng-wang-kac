import FengWangKac.BoltzmannMixedProjection

/-! # The two-label upper bound on a conditional collision -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

def bothChange (f a : Velocity → ℝ) (z : Event) :=
  (a (before z).1 + a (before z).2) * massChange f z

def mixedProduct (g f : Velocity → ℝ) (p : Pair) :=
  product g f p + product f g p

theorem bothChange_eq (hf : PositiveDensity f) (a : Velocity → ℝ) (z : Event) :
    bothChange f a z = mixedProduct (singleDensity f a) f (before z) * (gainRatio f z - 1) := by
  have he : mixedProduct (singleDensity f a) f (before z) =
      (a (before z).1 + a (before z).2) * product f f (before z) := by
    simp only [mixedProduct,singleDensity,product]
    ring
  rw [he,bothChange,gainRatio,mul_assoc,mul_sub,
    mul_div_cancel₀ _ (product_pos hf _).ne',mul_one]
  rfl

theorem bothChange_exchange (f a : Velocity → ℝ) (z : Event) :
    bothChange f a z = mixedChange f a z + mixedChange f a (exchange z) := by
  simp only [bothChange,mixedChange,massChange,incomingMass,outgoingMass,before_exchange,
    after_exchange,product_swap,Prod.fst_swap,add_mul]

theorem pair_exchange_preserving (W : Rate) :
    MeasurePreserving exchange W.pair.law W.pair.law :=
  W.exchange_preserving

theorem symmetrize_test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α ≃ᵐ α} (hp : MeasurePreserving e μ μ) {u v : α → ℝ} {C : ℝ}
    (hi : Integrable u μ) (he : (∫ z, u z ∂μ) = C) (hh : ∀ z, v z = u z + u (e z)) :
    Integrable v μ ∧ (∫ z, v z ∂μ) = 2 * C := by
  have hj : Integrable (fun z => u (e z)) μ := hp.integrable_comp_of_integrable hi
  rw [show v = fun z => u z + u (e z) from funext hh]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,hp.integral_comp' u,he,two_mul]

theorem Profile.both_projection (h : Profile F hf a b) (hb : W.pair.Bounded L)
    (hi : Integrable (fun V => F V * projection W f (V i))) :
    Integrable (bothChange f a) W.pair.law ∧
    (∫ z, bothChange f a z ∂W.pair.law) = 2 * marginalMean F i (projection W f) := by
  have h₁ := h.projection_test hb i
  have h₂ := h₁.1.mpr hi
  exact symmetrize_test (pair_exchange_preserving W) h₂ (h₁.2 h₂)
    (bothChange_exchange f a)

def conditionalFlux (f a : Velocity → ℝ) (b : Pair → ℝ) (z : Event) :=
  projectedLog (pairDensity f b) f z - bothChange f a z

theorem conditionalFlux_eq (hf : PositiveDensity f) (a : Velocity → ℝ) (b : Pair → ℝ)
    (z : Event) :
    let q := pairDensity f b
    let g := singleDensity f a
    conditionalFlux f a b z =
      q (before z) * log ((q (after z) / outgoingMass f z) /
        (q (before z) / incomingMass f z)) -
      mixedProduct g f (before z) * (gainRatio f z - 1) := by
  rw [conditionalFlux,bothChange_eq hf,projectedLog,logJump]
  dsimp only
  rw [div_div_div_comm]
  rfl

/-- An integrable lower function suffices to test any integrable upper
bound on the projected flux. The conditional likelihood may vanish. -/
theorem Profile.trial_projection (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) :
    ∃ g : Event → ℝ, Integrable g W.pair.law ∧ (∫ z, g z ∂W.pair.law) = trial W f n F ∧
      ∀ᵐ z ∂W.pair.law, (0 < b (before z) → 0 < b (after z)) ∧ g z ≤ conditionalFlux f a b z := by
  obtain ⟨G,hG,hI,hH⟩ := h.log_projection ht.logarithm
  obtain ⟨hi,he⟩ := h.both_projection hb ht.first
  refine ⟨_,hG.sub hi,?_,?_⟩
  · rw [integral_sub' hG hi,hI,he,trial,dif_pos hn]
  filter_upwards [hH] with z hz
  refine ⟨fun hp => ?_,sub_le_sub hz.2 le_rfl⟩
  have hh := hz.1 (mul_pos (product_pos hf _) hp)
  exact (mul_pos_iff_of_pos_left (product_pos hf _)).mp hh

theorem Profile.trial_le (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn)
    {G : Event → ℝ} (hi : Integrable G W.pair.law)
    (hu : ∀ᵐ z ∂W.pair.law, (0 < b (before z) → 0 < b (after z)) →
      conditionalFlux f a b z ≤ G z) :
    trial W f n F ≤ ∫ z, G z ∂W.pair.law := by
  obtain ⟨g,hg,he,ha⟩ := h.trial_projection hb ht
  rw [← he]
  refine integral_mono_ae hg hi ?_
  filter_upwards [ha,hu] with z hz hx using hz.2.trans (hx hz.1)

end FengWangKac.Boltzmann
