import FengWangKac.BoltzmannLogProjection
import FengWangKac.SharpGroupPermutation

/-! # Computing the production from a single ordered collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

theorem relabel_jump (W : Rate) (h : i ≠ j) (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (MeasurableEquiv.prodCongr (relabel ρ) (MeasurableEquiv.refl Direction))
      (W.particle (ρ.injective.ne h)).law (W.particle h).law := by
  exact weighted_equiv ((relabel_measurePreserving ρ).prod (MeasurePreserving.id surface))
    fun _ => rfl

theorem logPair_permute (W : Rate) (he : ExchangeableDensity F) (hf : PositiveDensity f)
    (h : i ≠ j) (ρ : Equiv.Perm (Fin n)) :
    logPair W F (tensorDensity f) i j = logPair W F (tensorDensity f) (ρ i) (ρ j) := by
  rw [logPair_eq _ _ _ h,logPair_eq _ _ _ (ρ.injective.ne h),
    ← (relabel_jump W h ρ).integral_comp' ((W.particle h).logFlux F (tensorDensity f))]
  apply integral_congr_ae
  let J := W.particle (ρ.injective.ne h)
  filter_upwards [J.ae_first (he ρ),J.ae_target (he ρ)] with x hx hy
  rw [logFlux_eq W hf h,logFlux_eq W hf (ρ.injective.ne h),Rate.particle_target]
  have hy' : F (collide i j (x.1 ∘ ρ) x.2) = F (J.target x) := by
    rw [collide_permute]
    rw [show J.target x = collide (ρ i) (ρ j) x.1 x.2 from W.particle_target _ _] at hy ⊢
    exact hy
  exact congrArg₂ (fun a b => logJump a b (gainRatio f (event (ρ i) (ρ j) x))) hx hy'

theorem logPair_common {l : Fin n} (W : Rate) (he : ExchangeableDensity F)
    (hf : PositiveDensity f) (h : i ≠ j) (h' : k ≠ l) :
    logPair W F (tensorDensity f) i j = logPair W F (tensorDensity f) k l := by
  obtain ⟨ρ,h₁,h₂⟩ := Sharp.Ghost.pair_permutation h h'
  simpa only [h₁,h₂] using logPair_permute W he hf h ρ

theorem twice_normalization {A : Fin n → Fin n → ℝ} {x : ℝ} (hn : 2 ≤ n)
    (he : ∀ i j, i < j → A i j = x) :
    2 * (normalization n * pairs A) = x := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh (i j : Fin n) (h : i < j) : A i j = x/2 + x/2 := by rw [he i j h]; ring
  rw [pairs_agree hh,pair_projection (fun _ : Fin n => x/2),normalization]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem twice_production (W : Rate) (hn : 2 ≤ n) (he : ExchangeableDensity F)
    (hf : PositiveDensity f) (h : i ≠ j) (k : Fin n) :
    2 * production W F f k =
      logPair W F (tensorDensity f) i j - 2 * marginalMean F i (projection W f) := by
  rw [production,mul_sub,marginalMean_eq he k i]
  exact congrArg (· - 2 * marginalMean F i (projection W f))
    (twice_normalization hn fun _ _ hl => logPair_common W he hf hl.ne h)

end FengWangKac.Boltzmann
