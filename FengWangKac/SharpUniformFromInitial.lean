import FengWangKac.SectionSixComparison
import FengWangKac.SharpInverseFromInitial

/-!
# Uniform entropy bounds with exponent two fifths

The inverse particle estimate permits comparison with equilibrium at a
time proportional to the logarithm of the particle count. We retain the
full exponent in the one-particle relaxation estimate.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

/-- The two time ranges, including the degenerate switching time for one particle. -/
theorem logarithmic_switch {A B C c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ H : ℝ → ℝ,
      (∀ t, 0 ≤ t → H t ≤ A * exp (B*t) / n) →
      (∀ s t, 0 ≤ s → s ≤ t → H t ≤ C * H s + C * exp (-c * s ^ (2 / 5 : ℝ))) →
      ∀ t, 0 ≤ t → H t ≤ D * exp (-d * (log n) ^ (2 / 5 : ℝ)) := by
  let d := min (1 / 2) (c / (2*B) ^ (2 / 5 : ℝ))
  let K := A * exp (1/2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + (C*K+C),by positivity,d,by unfold d; positivity,?_⟩
  intro n hn H hfin hcmp t ht
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hx := Real.log_nonneg hn'
  let s := log n / (2*B)
  let E := exp (-d * (log n) ^ (2 / 5 : ℝ))
  have hs : 0 ≤ s := by unfold s; positivity
  have he : 0 < E := exp_pos _
  have hp : (log n) ^ (2 / 5 : ℝ) ≤ log n + 1 := by
    rcases le_total (log n) 1 with h | h
    · exact (Real.rpow_le_one hx h (by norm_num : (0:ℝ) ≤ 2/5)).trans (by linarith)
    exact (Real.rpow_le_self_of_one_le h (by norm_num : (2/5:ℝ) ≤ 1)).trans (by linarith)
  have early (u : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) : H u ≤ K * E := by
    refine (hfin u hu).trans ?_
    unfold K E
    rw [mul_assoc,← Real.exp_add,mul_div_assoc,
      show exp (B*u) / n = exp (B*u - log n) by rw [exp_sub,exp_log hn₀]]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le
    have h := mul_le_mul_of_nonneg_right (show d ≤ 1/2 from min_le_left _ _)
      (Real.rpow_nonneg hx (2/5:ℝ))
    have hbs : B * u ≤ log n / 2 := by
      refine (mul_le_mul_of_nonneg_left hus hB.le).trans_eq ?_
      unfold s
      field_simp
    linarith
  rcases le_total t s with h | h
  · exact (early t ht h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le)
  have late : exp (-c * s ^ (2 / 5 : ℝ)) ≤ E := by
    unfold E s
    rw [exp_le_exp,div_rpow hx (by positivity)]
    have h' := mul_le_mul_of_nonneg_right
      (show d ≤ c / (2*B) ^ (2 / 5 : ℝ) from min_le_right _ _)
      (Real.rpow_nonneg hx (2/5:ℝ))
    convert neg_le_neg h' using 1 <;> ring
  refine (hcmp s t hs h).trans ((add_le_add (mul_le_mul_of_nonneg_left
    (early s hs le_rfl) hC.le) (mul_le_mul_of_nonneg_left late hC.le)).trans ?_)
  change C * (K * E) + C * E ≤ (K + (C*K+C)) * E
  nlinarith [mul_pos hK he]

/-- All times and all marginal orders for the same constructed Landau flow.
The entropy in the first bound is per particle. Marginal entropy is total. -/
theorem uniform_from_initial (a : InitialBounds) :
    ∃ D > (0:ℝ), ∃ d > (0:ℝ), ∀ {f : Velocity → ℝ} (hi : InitialDensity a f),
    ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
      F 0 =ᵐ[volume] tensorDensity f →
      let u := Landau.flow hi
      let E := D * exp (-d * (log n) ^ (2 / 5 : ℝ))
      (sSup ((fun t => normalizedEntropy (F t) (tensorDensity (u t))) '' Ici 0) ≤ E) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (sSup ((fun t => totalEntropy (marginalDensity hkn (F t))
          (tensorDensity (u t))) '' Ici 0) ≤ k * E) ∧
        sSup ((fun t => ∫ x, |marginalDensity hkn (F t) x -
          tensorDensity (u t) x|) '' Ici 0) ≤ √(2 * k * E) := by
  obtain ⟨A,hA,B,hB,hr⟩ := inverse_from_initial a
  obtain ⟨_,_,_,_,_,_,_,_,C,hC,c,hc,hcmp⟩ :=
    SectionSix.comparison a.H₀ a.I₀ a.gaussian_pos a.gradient_pos
  obtain ⟨D,hD,d,hd,h⟩ := logarithmic_switch hA hB hC hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,horig⟩ := original_from_initial a
  refine ⟨D,hD,d,hd,?_⟩
  intro f hi n hn F hF h₀ u E
  have hu := Landau.reference hi
  have hstart : F 0 =ᵐ[volume] tensorDensity (u 0) := by
    unfold u
    rwa [hu.initial]
  have htime := ((hcmp (a := a) rfl rfl rfl rfl u (hu.density hi) hu.solution hu.smooth
    (fun t ht => hu.mass t ht.le) hu.fisher).2 hn F hF hstart).time
  have hfull (t : ℝ) (ht : 0 ≤ t) : normalizedEntropy (F t) (tensorDensity (u t)) ≤ E :=
    h hn (fun t => normalizedEntropy (F t) (tensorDensity (u t)))
      (fun s hs => ((hr hi hn).2 F hF h₀ s hs).full s ⟨hs,le_rfl⟩) htime t ht
  have ho := ((horig hi).2.2.2 hn).2 F hF h₀
  refine ⟨csSup_le (nonempty_Ici.image _) ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hfull _ ht
  intro k hk hkn
  refine ⟨csSup_le (nonempty_Ici.image _) ?_,csSup_le (nonempty_Ici.image _) ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    dsimp only
    rw [totalEntropy_eq hk]
    exact mul_le_mul_of_nonneg_left ((ho.chain t ht hk hkn).1.trans (hfull t ht))
      (Nat.cast_nonneg _)
  rintro _ ⟨t,ht,rfl⟩
  have hchain := ho.chain t ht hk hkn
  exact (hchain.2.1.trans hchain.2.2.1).trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hfull t ht) (by positivity)))

end FengWangKac.Sharp
