"""
This script reproduces the single–variable Coppersmith stage used in our paper’s EPKE experiments,
with paper-consistent notation: p, q, N, e, d_p, d_q, r_p, r_q, d'_p, d'_q, k, ℓ, k', ℓ', and Ã (A_tilde).

It implements Lemma 8 (Case 1) and Lemma 9 (Case a) for the known LSB setting and Lemma 8 (Case 2) and Lemma 9 (Case b) for the known MSB setting
"""



import subprocess
import time



from time import process_time
def find_small_roots_via_coppersmith(a,N,X):
   """
   Finds small roots of f(x) = x + a mod N using the univariate Coppersmith method.
    See Lemma 9 in the CRT-RSA Additive Exponent Blinding paper.
   """
   global l_time, r_time, m
   
   R.<x> = QQ[]
   f = x + a
   #m = 16
   t = m 
   LatticeMatrix = Matrix(ZZ, m + t, m + t)
    

   for row in range(m + 1):
        shifted = (f^row *  N^(m-row))
        #print(shifted(x0)%(k1^m))
        shifted = shifted(x * X)
        shifted = R(shifted)
        for col in range(m + t):
            coeff = shifted.coefficient(col)  # coefficient of x^col
            LatticeMatrix[row, col] = ZZ(coeff)      # ensure it's an integer
    
    
   for j in range(1,  t):
        shifted = (f^m *  x^j)
        shifted = shifted(x * X)
        shifted = R(shifted)
        for col in range(m + t):
            coeff = shifted.coefficient(col)  # coefficient of x^col
            LatticeMatrix[m+j, col] = ZZ(coeff)      # ensure it's an integer  


   input_file = "input.txt"
   output_file = "output.txt"
    
   with open(input_file, "w") as f:
        f.write("[")  
        for i, row in enumerate(LatticeMatrix):
            f.write("[{}]".format(" ".join(map(str, row))))  
            if i < (LatticeMatrix.nrows() - 1):
                f.write("\n ")  
        f.write("\n]\n")         


   start_time = time.perf_counter()
    
    
   try:
        subprocess.run(["flatter", input_file, output_file], check=True)
        #print(f"Command 'flatter {input_file} {output_file}' executed successfully.")
        
   except subprocess.CalledProcessError as e:
        print(f"Error occurred: {e}")
        
        
        
        
   time_lll = time.perf_counter() - start_time
    
    
   import re

   # --- read only the first numeric row from 'output.txt' ---
   row0 = None
   with open(output_file, "r") as f:
     for line in f:
        nums = re.findall(r"-?\d+", line)   # handles spaces, [ ], negatives
        if nums:
            row0 = [ZZ(n) for n in nums]
            break

   if row0 is None:
      raise ValueError("No numeric row found in flatter output")

   # --- build g from that first row only ---
   # (x already from: R.<x> = QQ[] above)
   cols = min(len(row0), m + t)  # don’t overrun if basis is narrower
   g = sum((QQ(row0[j]) / (QQ(X)**j)) * x**j for j in range(cols))

   start = process_time()
   roots = list(set([r[0] for r in g.roots()]))
   
   time_root = process_time() - start
   
   return roots, time_lll, time_root


def Lemma9(N, k, P, E1, r1, E2, r2): #factor_via_crt_modular_equations

   # Relation: p = E2·x2 + r2
   
   
   
   global l_time, r_time
   
   x1 = (k*P - r1)//E1
   x2 = (P - r2)//E2
   

   r2_tilde = ((inverse_mod(k*E2//gcd(E1,E2), E1//gcd(E1,E2)))*((r1-k*r2)//(gcd(E1,E2))))%( E1//gcd(E1,E2))
   
   
   
   x2 = (P - r2)//E2
   
   x2_tilde = (x2- r2_tilde)//(E1//gcd(E1,E2)) 
   
   r2_cap = E2*r2_tilde + r2
   
   P_es = lcm(E1,E2)*x2_tilde + r2_cap
   
   
   if(x2<= E1//gcd(E1,E2)):
       if(gcd(P_es, N)>1):
          return gcd(P_es, N)
       if(gcd(P_es + E1//gcd(E1,E2), N) > 1):
          return gcd(P_es + E1//gcd(E1,E2), N)
   
   
   
   
   a = (r2_cap*inverse_mod(lcm(E1,E2),N))%N
   
   
   
   X = ZZ.random_element(x2_tilde + 1, 2 * x2_tilde)
   
   ROOTS, time_lll, time_root = find_small_roots_via_coppersmith(a,N, X)
   for root in ROOTS:
     if(root in ZZ):
       if((gcd(a + root, N) > 1) and  (gcd(a + root, N) < N)):
          l_time = l_time + time_lll
          r_time = r_time + time_root
          return gcd(a+root,N)
       
       
   # Relation: kp = E1·x1 + r1
   inv_E1_mod_kE2 = inverse_mod(E1 // gcd(E1, E2), k * E2 // gcd(E1, E2))
   reduced_offset = inv_E1_mod_kE2 * (k * r2 - r1) // gcd(E1, E2)
   r1_tilde = reduced_offset % (k * E2 // gcd(E1, E2))

   
   x1 = (k*P-r1)//E1
   
   
   if(x1 <= k*E2//gcd(E1,E2)):
       x1 = r1_tilde
       kP_es = E1*x1 + r1
       if(gcd(kP_es, N) > 1):
           return gcd(kP_es, N)
       x1 = r1_tilde +   k*E2//gcd(E1,E2) 
       kP_es = E1 * x1 + r1
       if(gcd(kP_es, N) > 1):
           return gcd(kP_es, N)
       
       
       
   x1_tilde = (x1 - r1_tilde)//(k*E2//gcd(E1,E2))    
   r1_cap = (E1 * r1_tilde + r1)//k 
   b = (r1_cap*inverse_mod(lcm(E1,E2),N))%N
   
   X = ZZ.random_element(x1_tilde + 1, 2 * x1_tilde)
   
   
   ROOTS, time_lll, time_root = find_small_roots_via_coppersmith(b,N, X)
   for root in ROOTS:
     if(root in ZZ):
       if((gcd(b + root, N) > 1) and  (gcd(b + root, N) < N)):
       
           l_time = l_time + time_lll
           r_time = r_time + time_root
           return gcd(b+ root, N)
       





def simulate_partial_key_exposure_attack(n_bits, e_bits, r_bits, i_bits, j_bits):
    """
    Simulates a two-step PKE attack on CRT-RSA with additive exponent blinding.
    Implements recovery based on lattice small root techniques as described in Lemma 9.
    """

    from time import process_time
    global l_time, cc, Known_LSB
   
    # Step 1: Key and parameters
    BITLEN_pq = (n_bits // 2) - 1
    while True:
        P = next_prime(ZZ.random_element(2^BITLEN_pq, 2^(BITLEN_pq + 1)))
        Q = next_prime(ZZ.random_element(2^BITLEN_pq, 2^(BITLEN_pq + 1)))
        N = P * Q
        if N.nbits() == n_bits:
            break
            
    
    N = P * Q
    phiN = (P - 1)*(Q - 1)
    
    while True:
        if(e_bits == 17):
           e = 2^16 + 1
        else:   
           e = ZZ.random_element(2^(e_bits - 1), 2^e_bits)
        
        if gcd(e, phiN) == 1 :
            break
    
    dp = inverse_mod(e, P - 1)
    dq = inverse_mod(e, Q - 1)
    if(r_bits>0):
       rp = ZZ.random_element(2^(r_bits - 1), 2^r_bits)
       rq = ZZ.random_element(2^(r_bits - 1), 2^r_bits)
    else:
       rp = 0
       rq = 0
    dp_blinded = dp + rp * (P - 1)
    dq_blinded = dq + rq * (Q - 1)

    # Step 2: Split MSBs and LSBs
    dp_L = dp_blinded % (2^i_bits)
    dp_M = (dp_blinded - dp_L)//2^i_bits
    dq_L = dq_blinded % (2^i_bits)
    dq_M = (dq_blinded - dq_L)//2^i_bits
     
     
    
    k_prime = (e * dp_blinded-1) // (P - 1)
    l_prime = (e * dq_blinded-1) // (Q - 1)
    
     
    
    
    P_L = P % (2^j_bits)
    P_M = (P- P_L)//2^j_bits
    
    
    m  = min(i_bits, j_bits)
    
    if(Known_LSB==1):
      GCD = gcd(P_L-1,2^m)
      Estimated_k_prime = (inverse_mod((P_L -1)//GCD, 2^m//GCD )*(e*dp_L-1)//(GCD))%(2^m//GCD)
    
      g = gcd(Estimated_k_prime,  e*2^i_bits)
      k_tilde = Estimated_k_prime//g
    
      E1 = e*2^i_bits//g
      r1 = (Estimated_k_prime - 1+e*dp_L)//g
      E2 = 2^j_bits
      r2 = P_L
      x2 = (P - r2)//E2
      return (Lemma9(N,  k_tilde, P,  E1, r1, E2 , r2)==P)
    else:
      Estimated_k_prime = round(2^i_bits*e*dp_M/(2^j_bits*P_M))
      E1 = e
      r1 = e*2^i_bits*dp_M + Estimated_k_prime - 1
      E2 = 1
      r2 = 2^j_bits*P_M
      return (Lemma9(N,  Estimated_k_prime, P,  E1, r1, E2 , r2)==P)
    






#Set Log_r_p = 0 for normal RSA




M = [16, 26, 36,     16, 22, 28,     16, 20, 24,     18, 24, 25, 24, 24,     16,18,20,20,18,   16,18,20,18,18 ]
Log_N = [1024, 1024, 1024,   2048,2048,2048,    3072,3072,3072,     1024,1024,1024,1024,1024,     2048,2048,2048,2048,2048,    3072,3072,3072,3072,3072   ]
Log_e = [128,128,128,        256,256,256,       384,384,384,        64,43,17,17,96,               149,128,85,192,17,           235,213,171,288,17]

Log_r_p = [0,0,0,              0,0,0,            0,0,0,                     32,64,128,96,32,                32,64,128,64,96,            32,64,128,96,96]
dp_unknown_bits = [373, 377, 379,    750, 754, 757,     1126, 1130, 1134,      440, 456, 484, 485, 400,      671, 684, 708, 748, 605,      1006, 1018, 1040, 1126, 852]
p_unknown_bits =   [373, 377, 379,     750, 754, 757,       1126, 1130, 1134,     300, 288, 264, 264, 344,      840, 824, 794, 756, 904,      1264, 1252, 1230, 1146, 1416]


table_config  = []




Known_LSB = 1




for i in range(len(Log_N)):
   if(Known_LSB==1):
       a = (Log_N[i], Log_e[i], Log_r_p[i], Log_N[i]//2 + Log_r_p[i] - dp_unknown_bits[i], Log_N[i]//2 - p_unknown_bits[i]) # Log_N[i]//2 + Log_r_p[i] - dp_unknown_bits[i] is the number of known LSBs of d_p
   else:
       a = (Log_N[i], Log_e[i], Log_r_p[i], dp_unknown_bits[i], p_unknown_bits[i]) #dp_unknown_bits[i] is the number of unknown LSBs of d_p. So remaining Log_N[i]//2 + Log_r_p[i] - dp_unknown_bits[i] are known MSBs
       
       
   table_config.append(a)

flag = 0
for config in table_config:
 
 print(f"len(N)={config[0]}  len(e)={config[1]}  log_r={config[2]}  i={config[3]}  j={config[4]}") #In known LSBs case, i & j correspond to known LSBs but in known MSBs case, i & j correspond unknown MSBs

 
 
 n_bits, e_bits, r_bits, i_bits, j_bits = config
 l_time = 0
 r_time = 0
 success = 0
  
 m = M[flag]  
 flag = flag + 1
 
 for _ in range(10):
  n_bits, e_bits, r_bits, i_bits, j_bits = config
    
  result = simulate_partial_key_exposure_attack(n_bits, e_bits, r_bits, i_bits, j_bits)
  if(result == True):
     success = success + 1
  if(Known_LSB == 1):   
     print(f"Known LSBs case:  LLL time (sum): {l_time:.3f}s   Root time (sum): {r_time:.3f}s   Success: {success}/10")

  else:   
     print(f"Known MSBs case:  LLL time (sum): {l_time:.3f}s   Root time (sum): {r_time:.3f}s   Success: {success}/10")


 print('-------------------------------------------------') 
 
